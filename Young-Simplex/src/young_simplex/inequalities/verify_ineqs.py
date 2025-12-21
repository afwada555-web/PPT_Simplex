"""Match block-derived PPT inequalities against published formulas.

Each cut produces linear inequalities in the weights by requiring every block of
the partial transpose to be positive semidefinite. This module compares those
derived inequalities to the analytic expressions listed in the paper, checking
that they agree up to positive rescaling. All computations stay rational so that
``MATCH`` means exact symbolic agreement.
"""
import logging
from dataclasses import dataclass
from typing import Iterable, List

import sympy as sp

from young_simplex.guard import ensure_no_float
from young_simplex.verify import get_ppt_inequalities_for_cut
from young_simplex.verify import get_blocks_for_cut
from young_simplex.inequalities.ppt_from_blocks import _assert_symmetric_2x2

W4_RAW, W31_RAW, W22_RAW, W211_RAW = sp.symbols("w_4 w_31 w_22 w_211")
W4, W31, W22, W211 = sp.symbols("w4 w31 w22 w211")


@dataclass
class LinearForm:
    name: str
    expr: sp.Expr
    coeffs: tuple[sp.Rational, sp.Rational, sp.Rational, sp.Rational]


@dataclass
class MatchResult:
    name: str
    expr: sp.Expr
    coeffs: tuple[sp.Rational, sp.Rational, sp.Rational, sp.Rational]
    matched: str | None
    scale: sp.Rational | None
    status: str


@dataclass
class DeterminantMatch:
    name: str
    expr: sp.Expr
    matched: str | None
    scale: sp.Rational | None
    status: str


@dataclass
class DeterminantCutResult:
    cut: str
    block_type: str
    multiplicity: int
    matches: list[DeterminantMatch]
    expected_names: list[str]
    missing: list[str]
    extra: list[str]
    status: str


@dataclass
class CutInequalityResult:
    cut: str
    matches: list[MatchResult]
    missing: list[str]
    extra: list[str]
    expected_names: list[str]
    status: str


def _expected_forms() -> dict[str, list[LinearForm]]:
    """Return the reference inequalities (``f_j``/``g_j``) from the paper."""
    f_exprs = [
        ("f1", -15 * W22 + 4 * W31 + 24 * W4),
        ("f2", 3 * W22 - 2 * W31 + 6 * W4),
        ("f3", 5 * W22 + 2 * W31 + 2 * W4),
        ("f4", 5 * W22 + 2 * W31 + 2 * W4 - 2),
        ("f5", W22 + 2 * W31 + W4 - 1),
        ("f6", -W22 - 4 * W31 - 4 * W4 + 4),
        ("f7", -5 * W22 - 4 * W31 - 5 * W4 + 5),
    ]

    g_exprs = [
        ("g1", -W31 + 9 * W4),
        ("g2", W31 + W4),
        ("g3", sp.Rational(5, 4) * W22 + sp.Rational(2, 3) * W31 + sp.Rational(1, 2) * W4 - sp.Rational(1, 2)),
        ("g4", -7 * W22 + 8 * W31 + 2 * W4 - 2),
        ("g5", -W22 - W31 - W4 + 1),
        ("g6", -5 * W22 - 8 * W31 - 10 * W4 + 10),
    ]

    expected: dict[str, list[LinearForm]] = {}
    for cut, records in [("12|34", f_exprs), ("1|234", g_exprs)]:
        forms: list[LinearForm] = []
        for name, expr in records:
            ensure_no_float(expr, context=f"expected inequality {name}")
            coeffs = _coeff_vector(expr)
            forms.append(LinearForm(name=name, expr=expr, coeffs=coeffs))
        expected[cut] = forms
    return expected


def _normalize_det_expr(expr: sp.Expr) -> sp.Expr:
    """Canonicalize a determinant inequality for the Young simplex.

    The ``13|24`` cut carries 2×2 structural blocks whose PPT constraint comes
    from ``det(B(w)) >= 0`` rather than from scalar entries. Eliminating
    ``w_211`` keeps comparisons deterministic when matching against the expected
    analytic formula ``h5``.
    """

    ensure_no_float(expr, context="determinant inequality raw expression")
    mapped = expr.subs(
        {
            W211_RAW: 1 - W4 - W31 - W22,
            W211: 1 - W4 - W31 - W22,
            W4_RAW: W4,
            W31_RAW: W31,
            W22_RAW: W22,
        }
    )
    mapped = sp.together(sp.cancel(mapped))
    mapped = sp.factor(mapped)
    ensure_no_float(mapped, context="determinant inequality normalized expression")
    return mapped


def _normalize_scalar_block_expr(expr: sp.Expr) -> sp.Expr:
    """Canonicalize a scalar block entry for logging and grouping.

    The function eliminates ``w_211`` via ``1 - w4 - w31 - w22`` so expressions
    can be compared deterministically. A positive rational overall factor is
    stripped to keep equivalent scalars identical under grouping while
    preserving sign information.
    """

    ensure_no_float(expr, context="scalar block entry raw expression")
    mapped = expr.subs(
        {
            W211_RAW: 1 - W4 - W31 - W22,
            W211: 1 - W4 - W31 - W22,
            W4_RAW: W4,
            W31_RAW: W31,
            W22_RAW: W22,
        }
    )
    mapped = sp.together(sp.cancel(sp.simplify(mapped)))
    mapped = sp.factor(mapped)
    coeff, factors = sp.factor_terms(mapped, fraction=True).as_coeff_mul()
    if isinstance(coeff, (sp.Rational, int)) and sp.Rational(coeff) > 0:
        mapped = sp.Mul(*factors) if factors else sp.Integer(1)
    ensure_no_float(mapped, context="scalar block entry normalized expression")
    return mapped


def _simplify_scalar_block_expr(expr: sp.Expr) -> sp.Expr:
    """Simplify a scalar block entry without removing overall scale.

    The expression is rewritten in terms of ``(w4, w31, w22)`` only (with
    ``w211`` eliminated) and rationally simplified for deterministic display and
    matching. Positive rational prefactors are preserved so that scale tracking
    remains possible when comparing against ``f_j``/``g_j``.
    """

    ensure_no_float(expr, context="scalar block entry raw expression")
    mapped = expr.subs(
        {
            W211_RAW: 1 - W4 - W31 - W22,
            W211: 1 - W4 - W31 - W22,
            W4_RAW: W4,
            W31_RAW: W31,
            W22_RAW: W22,
        }
    )
    mapped = sp.together(sp.cancel(sp.simplify(mapped)))
    ensure_no_float(mapped, context="scalar block entry simplified expression")
    return mapped


def _normalize_expr(expr: sp.Expr) -> sp.Expr:
    """Eliminate ``w_211`` using ``1 - w4 - w31 - w22`` and canonicalize."""
    ensure_no_float(expr, context="raw inequality expression")
    mapped = expr.subs(
        {
            W211_RAW: 1 - W4 - W31 - W22,
            W211: 1 - W4 - W31 - W22,
            W4_RAW: W4,
            W31_RAW: W31,
            W22_RAW: W22,
        }
    )
    mapped = sp.expand(mapped)
    mapped = sp.together(sp.cancel(mapped))
    ensure_no_float(mapped, context="normalized inequality expression")
    return mapped


def _coeff_vector(expr: sp.Expr) -> tuple[sp.Rational, sp.Rational, sp.Rational, sp.Rational]:
    """Extract the linear coefficients of an inequality in the ``(w22,w31,w4,1)`` basis."""
    mapped = _normalize_expr(expr)
    poly = sp.Poly(mapped, W22, W31, W4)
    if poly.total_degree() > 1:
        raise ValueError(f"Non-linear expression encountered: {expr}")

    coeffs = (
        sp.Rational(poly.coeff_monomial(W22)),
        sp.Rational(poly.coeff_monomial(W31)),
        sp.Rational(poly.coeff_monomial(W4)),
        sp.Rational(poly.coeff_monomial(1)),
    )
    for coeff in coeffs:
        ensure_no_float(coeff, context="linear coefficient")
    return coeffs


def _positive_ratio(
    candidate: tuple[sp.Rational, sp.Rational, sp.Rational, sp.Rational],
    target: tuple[sp.Rational, sp.Rational, sp.Rational, sp.Rational],
) -> sp.Rational | None:
    """Check if two coefficient vectors differ by a positive rational factor."""
    ratio: sp.Rational | None = None
    for cand_val, target_val in zip(candidate, target):
        if target_val == 0:
            if cand_val != 0:
                return None
            continue
        candidate_ratio = sp.together(sp.cancel(sp.Rational(cand_val) / sp.Rational(target_val)))
        ensure_no_float(candidate_ratio, context="candidate scale factor")
        if candidate_ratio <= 0:
            return None
        if ratio is None:
            ratio = candidate_ratio
            continue
        if sp.simplify(candidate_ratio - ratio) != 0:
            return None
    return ratio


def _match_scalar(expr: sp.Expr, expected_dict: dict[str, sp.Expr]) -> tuple[str | None, sp.Rational | None]:
    """Return the (label, scale) if ``expr`` matches an expected inequality.

    The matching criterion is ``expr = c * ref`` for some positive rational
    ``c`` where ``ref`` is one of the known ``f_j`` or ``g_j`` expressions. If
    no such ``c`` exists, ``(None, None)`` is returned.
    """

    for name, ref in expected_dict.items():
        ratio = sp.together(sp.cancel(sp.simplify(expr / ref)))
        ensure_no_float(ratio, context=f"scalar match ratio {name}")
        if ratio.is_rational and ratio > 0:
            return name, sp.Rational(ratio)
    return None, None


def _dedupe_forms(forms: Iterable[sp.Expr]) -> list[LinearForm]:
    """Remove duplicate inequalities up to scaling and assign deterministic labels."""
    unique: dict[tuple[sp.Rational, ...], sp.Expr] = {}
    for expr in forms:
        coeffs = _coeff_vector(expr)
        if coeffs not in unique:
            unique[coeffs] = _normalize_expr(expr)
    linear_forms: list[LinearForm] = []
    for idx, (coeffs, expr) in enumerate(sorted(unique.items()), start=1):
        linear_forms.append(LinearForm(name=f"a{idx}", expr=expr, coeffs=coeffs))
    return linear_forms


def _compare_forms(cut: str, expected: list[LinearForm], actual: list[LinearForm]) -> CutInequalityResult:
    """Match derived inequalities against expected ones up to positive rescaling."""
    remaining_expected = list(expected)
    matches: list[MatchResult] = []
    extra: list[str] = []

    for form in actual:
        matched_name: str | None = None
        matched_scale: sp.Rational | None = None
        for idx, target in enumerate(remaining_expected):
            ratio = _positive_ratio(form.coeffs, target.coeffs)
            if ratio is not None:
                matched_name = target.name
                matched_scale = ratio
                remaining_expected.pop(idx)
                break
        status = "MATCH" if matched_name else "EXTRA"
        matches.append(
            MatchResult(
                name=form.name,
                expr=form.expr,
                coeffs=form.coeffs,
                matched=matched_name,
                scale=matched_scale,
                status=status,
            )
        )
        if status == "EXTRA":
            extra.append(form.name)

    missing = [form.name for form in remaining_expected]
    status = "PASS" if not missing and not extra else "FAIL"
    expected_names = [form.name for form in expected]
    return CutInequalityResult(
        cut=cut,
        matches=matches,
        missing=missing,
        extra=extra,
        expected_names=expected_names,
        status=status,
    )


def _log_cut_result(result: CutInequalityResult, logger: logging.Logger) -> None:
    """Explain which inequalities matched for a given cut."""
    logger.info("[cut=%s] inequality match %s", result.cut, result.status)
    logger.info("  expected labels: %s", ", ".join(result.expected_names))
    logger.info("  %-6s %-40s %-12s %-8s", "name", "a_j(w) with w211 eliminated", "match", "scale")
    for match in result.matches:
        scale_text = "-" if match.scale is None else str(sp.together(sp.cancel(match.scale)))
        match_text = match.matched or "(none)"
        logger.info("  %-6s %-40s %-12s %-8s", match.name, str(match.expr), match_text, scale_text)
    if result.missing:
        logger.info("  missing expected: %s", ", ".join(sorted(result.missing)))
    if result.extra:
        logger.info("  extra actual: %s", ", ".join(sorted(result.extra)))


def _positive_rational_scale_expr(candidate: sp.Expr, target: sp.Expr) -> sp.Rational | None:
    """Return the positive rational ``r`` such that ``candidate = r * target``.

    The function returns ``None`` when the ratio contains free symbols, carries a
    non-positive sign, or is not a rational number. This keeps comparisons purely
    symbolic while enforcing the positivity condition required for inequality
    matching.
    """

    ratio = sp.together(sp.cancel(sp.simplify(candidate / target)))
    ensure_no_float(ratio, context="determinant scale factor")
    if ratio.free_symbols:
        return None
    try:
        rational_ratio = sp.Rational(ratio)
    except (TypeError, ValueError):
        return None
    if rational_ratio <= 0:
        return None
    return rational_ratio


def _positive_coeff_and_shape(expr: sp.Expr) -> tuple[sp.Rational, sp.Expr]:
    """Extract a positive rational coefficient and the corresponding shape.

    Determinants are grouped by symbolic shape modulo an overall positive
    rational factor. This helper factors that scalar out while keeping the shape
    factored for clearer logging.
    """

    coeff, _ = sp.factor_list(expr)
    coeff = sp.Rational(coeff)
    if coeff < 0:
        expr = -expr
        coeff = -coeff
    shape = sp.factor(sp.simplify(expr / coeff))
    ensure_no_float(shape, context="determinant shape expression 13|24")
    return coeff, shape


def _match_to_fg(
    expr: sp.Expr,
    f_dict: dict[str, sp.Expr],
    g_dict: dict[str, sp.Expr],
) -> tuple[str | None, sp.Rational | None]:
    """Match ``expr`` against ``f_j``/``g_j`` atoms up to positive scaling."""

    for name, ref in list(f_dict.items()) + list(g_dict.items()):
        scale = _positive_rational_scale_expr(expr, ref)
        if scale is not None:
            return name, scale
    return None, None


def verify_crossing_det_inequality(logger: logging.Logger) -> DeterminantCutResult:
    """Check the 13|24 PPT determinants against all expected forms.

    The crossed bipartition decomposes into structural 2×2 symmetric blocks. The
    PPT constraint for each such block is captured entirely by ``det(B(w)) >= 0``
    once the 1×1 diagonal slices have enforced nonnegativity of the diagonal
    entries. This verifier compares every structural determinant to the five
    determinant families derived analytically, allowing a positive rational
    rescaling for each family.
    """

    expected_forms: list[tuple[str, sp.Expr]] = [
        ("H1", (W22 + 2 * W31 + W4 - 1) ** 2),
        ("H2", (-15 * W22 + 4 * W31 + 24 * W4) ** 2),
        ("H3", (5 * W22 + 2 * W31 + 2 * W4) ** 2),
        ("H4", (5 * W22 + 2 * W31 + 2 * W4) * (5 * W22 + 2 * W31 + 2 * W4 - 2)),
        ("H5", (5 * W22 + 4 * W31 + 5 * W4 - 5) ** 2),
    ]

    blocks = get_blocks_for_cut("13|24", block_mode="struct")
    two_by_twos = [blk for blk in blocks if blk.matrix.shape == (2, 2)]
    if not two_by_twos:
        match = DeterminantMatch(
            name="d1", expr=sp.Integer(0), matched=None, scale=None, status="FAIL"
        )
        return DeterminantCutResult(
            cut="13|24",
            block_type="2x2",
            multiplicity=0,
            matches=[match],
            expected_names=[name for name, _ in expected_forms],
            missing=[name for name, _ in expected_forms],
            extra=[match.name],
            status="FAIL",
        )

    logger.info("[cut=13|24] analyzing structural 2x2 determinants")

    det_records: list[tuple[sp.Expr, sp.Rational, sp.Expr, int]] = []

    for det_idx, blk in enumerate(two_by_twos, start=1):
        _assert_symmetric_2x2(blk.matrix)
        a = blk.matrix[0, 0]
        b = blk.matrix[0, 1]
        c = blk.matrix[1, 1]
        ensure_no_float(a, context="2x2 block entry a(13|24)")
        ensure_no_float(b, context="2x2 block entry b(13|24)")
        ensure_no_float(c, context="2x2 block entry c(13|24)")

        det_expr = _normalize_det_expr(sp.factor(sp.together(sp.cancel(a * c - b * b))))
        det_factor = sp.factor(sp.simplify(det_expr))
        ensure_no_float(det_factor, context="structural determinant expression 13|24")

        coeff, shape = _positive_coeff_and_shape(det_factor)

        logger.info("  det[%d](w) = %s", det_idx, det_factor)
        logger.info("    shape (up to +Q*): %s", shape)
        logger.info("    scale (det/shape): %s", coeff)
        logger.info("    factor_list: %s", sp.factor_list(det_factor))

        det_records.append((det_factor, coeff, shape, blk.multiplicity))

    grouped: dict[sp.Expr, dict[str, object]] = {}
    for det_expr, coeff, shape, multiplicity in det_records:
        info = grouped.setdefault(
            shape,
            {"multiplicity": 0, "scales": [], "representative": det_expr},
        )
        info["multiplicity"] += multiplicity
        info["scales"].append(coeff)

    logger.info("[cut=13|24] determinant groups (up to positive rational scale)")
    for idx, (shape, info) in enumerate(sorted(grouped.items(), key=lambda item: str(item[0])), start=1):
        scale_samples = sorted({sp.together(sp.cancel(s)) for s in info["scales"]}, key=str)
        logger.info(
            "  g%-3d mult=%-3d scale_samples=%s expr=%s",
            idx,
            info["multiplicity"],
            scale_samples,
            shape,
        )

    remaining_expected = dict(expected_forms)
    matches: list[DeterminantMatch] = []
    extra: list[str] = []

    for idx, (shape, info) in enumerate(sorted(grouped.items(), key=lambda item: str(item[0])), start=1):
        representative_expr = info["representative"]
        matched_name: str | None = None
        matched_scale: sp.Rational | None = None
        for name, expected_expr in list(remaining_expected.items()):
            scale = _positive_rational_scale_expr(representative_expr, expected_expr)
            if scale is not None:
                matched_name = name
                matched_scale = scale
                remaining_expected.pop(name)
                break
        status = "MATCH" if matched_name else "EXTRA"
        match_name = f"d{idx}"
        matches.append(
            DeterminantMatch(
                name=match_name,
                expr=shape,
                matched=matched_name,
                scale=matched_scale,
                status=status,
            )
        )
        if status == "EXTRA":
            extra.append(match_name)

    missing = sorted(remaining_expected.keys())
    status = "PASS" if not missing and not extra else "FAIL"

    return DeterminantCutResult(
        cut="13|24",
        block_type="2x2",
        multiplicity=sum(info["multiplicity"] for info in grouped.values()),
        matches=matches,
        expected_names=[name for name, _ in expected_forms],
        missing=missing,
        extra=extra,
        status=status,
    )


def log_cross_result(result: DeterminantCutResult, logger: logging.Logger) -> None:
    logger.info("[cut=%s] inequality match %s", result.cut, result.status)
    logger.info("  block type: %s", result.block_type)
    logger.info("  multiplicity: %d", result.multiplicity)
    logger.info(
        "  note: for cut 13|24, verification targets PPT inequality derivation;\n"
        "        structural 2x2 blocks are compared via determinant only\n"
        "        (trace and entrywise equality are not required)."
    )
    logger.info("")
    logger.info("  %-6s %-40s %-12s %-8s", "name", "det(B)(w) with w211 eliminated", "match", "scale")
    for match in result.matches:
        scale_text = "-" if match.scale is None else str(sp.together(sp.cancel(match.scale)))
        match_text = match.matched or "(none)"
        logger.info("  %-6s %-40s %-12s %-8s", match.name, str(match.expr), match_text, scale_text)
    if result.missing:
        logger.info("  missing expected: %s", ", ".join(sorted(result.missing)))
    if result.extra:
        logger.info("  extra actual: %s", ", ".join(sorted(result.extra)))


def dump_scalar_blocks_for_crossing(logger: logging.Logger) -> None:
    """Log the scalar (1x1) structural blocks for the ``13|24`` cut."""

    blocks = get_blocks_for_cut("13|24", block_mode="struct")
    scalars = [blk for blk in blocks if blk.matrix.shape == (1, 1)]

    logger.info("[cut=13|24] scalar 1x1 blocks (match to f/g)")
    if not scalars:
        logger.info("  none found")
        return

    expected_forms = _expected_forms()
    f_dict = {form.name: form.expr for form in expected_forms["12|34"]}
    g_dict = {form.name: form.expr for form in expected_forms["1|234"]}
    entries: list[
        tuple[str, int, sp.Expr, sp.Expr, str | None, sp.Rational | None]
    ] = []
    unmatched_labels: list[str] = []
    for idx, blk in enumerate(scalars, start=1):
        raw_expr = blk.matrix[0, 0]
        ensure_no_float(raw_expr, context="scalar block entry 13|24")
        simplified = _simplify_scalar_block_expr(raw_expr)
        normalized = _normalize_scalar_block_expr(raw_expr)
        match_name, match_scale = _match_to_fg(simplified, f_dict, g_dict)
        label = f"s{idx}"
        entries.append(
            (label, blk.multiplicity, simplified, normalized, match_name, match_scale)
        )
        if match_name is None:
            unmatched_labels.append(label)

        scale_text = "-" if match_scale is None else sp.together(sp.cancel(match_scale))
        match_text = match_name or "NONE"
        logger.info(
            "  %-4s expr=%s match=%s scale=%s mult=%d",
            label,
            simplified,
            match_text,
            scale_text,
            blk.multiplicity,
        )

    total_scalars = sum(mult for _, mult, _, _, _, _ in entries)
    logger.info("  total multiplicity: %d", total_scalars)

    grouped: dict[sp.Expr, dict[str, object]] = {}
    for label, mult, _, normalized, match_name, match_scale in entries:
        info = grouped.setdefault(
            normalized, {"multiplicity": 0, "labels": [], "matches": set(), "scales": set()}
        )
        info["multiplicity"] += mult
        info["labels"].append(label)
        if match_name:
            info["matches"].add(match_name)
        if match_scale:
            info["scales"].add(sp.together(sp.cancel(match_scale)))

    logger.info("  grouped (normalized, scale-free):")
    for idx, (expr, info) in enumerate(sorted(grouped.items(), key=lambda item: str(item[0])), start=1):
        logger.info(
            "    g%-3d mult=%-3d labels=%s matches=%s scales=%s expr=%s",
            idx,
            info["multiplicity"],
            ",".join(sorted(info["labels"])),
            ",".join(sorted(info["matches"])) if info["matches"] else "-",
            sorted(info["scales"]) if info["scales"] else "-",
            expr,
        )

    logger.info("  factor summaries (SymPy factor_list):")
    for label, (expr, _) in enumerate(sorted(grouped.items(), key=lambda item: str(item[0])), start=1):
        factors = sp.factor_list(expr)
        ensure_no_float(factors, context="scalar block factorization 13|24")
        logger.info("    s%-3d %s", label, factors)

    if unmatched_labels:
        logger.warning("  unmatched scalar blocks: %s", ", ".join(unmatched_labels))


def verify_expected_inequalities(
    logger: logging.Logger | None = None,
) -> list[CutInequalityResult | DeterminantCutResult]:
    """Compare block-derived PPT inequalities with the paper for all cuts."""
    if logger is None:
        logger = logging.getLogger("verify_all")

    expected_map = _expected_forms()
    cut_results: List[CutInequalityResult | DeterminantCutResult] = []

    for cut in ("12|34", "1|234"):
        raw_forms = get_ppt_inequalities_for_cut(cut)
        actual_forms = _dedupe_forms(raw_forms)
        result = _compare_forms(cut, expected_map[cut], actual_forms)
        _log_cut_result(result, logger)
        cut_results.append(result)

    det_result = verify_crossing_det_inequality(logger)
    dump_scalar_blocks_for_crossing(logger)
    log_cross_result(det_result, logger)
    cut_results.append(det_result)

    overall_status = "PASS" if all(res.status == "PASS" for res in cut_results) else "FAIL"
    logger.info("[ineqs] overall status: %s", overall_status)
    return cut_results


__all__ = [
    "verify_expected_inequalities",
    "CutInequalityResult",
    "MatchResult",
    "LinearForm",
    "DeterminantCutResult",
    "DeterminantMatch",
    "dump_scalar_blocks_for_crossing",
    "verify_crossing_det_inequality",
    "log_cross_result",
]
