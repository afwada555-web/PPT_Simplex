"""CLI entry point for the PPT reconstruction reproducibility package.

This script walks through the entire verification pipeline for the supported
bipartitions. For each cut it builds the symbolic partial transpose, switches to
the block-adapted basis, reconstructs the PT from stored blocks, and checks that
the difference is exactly zero. Optionally it also matches the block-derived
PPT inequalities against the analytic formulas quoted in the paper. The CLI is
meant to be read alongside the logged output, so comments below explain what
each line of output certifies.
"""
from __future__ import annotations

import argparse
import datetime
import json
import logging
import pathlib
import sys
from dataclasses import asdict, dataclass
from typing import Iterable, List

import sympy as sp

from young_simplex.blocks.reconstruct import Block, reconstruct_direct_sum
from young_simplex.inequalities.ppt_from_blocks import ppt_inequalities_from_blocks
from young_simplex.inequalities.verify_ineqs import (
    dump_scalar_blocks_for_crossing,
    log_cross_result,
    verify_crossing_det_inequality,
    verify_expected_inequalities,
)
from young_simplex.youngsym.ppt_inequalities import f_exprs, g_exprs
from young_simplex.verify import (
    VerificationResult,
    discover_index_map_13_24,
    get_blocks_for_cut,
    run_verification,
    verify_cut,
)

PROJECT_ROOT = pathlib.Path(__file__).resolve().parents[3]
SUPPORTED_CUTS = ["12|34", "1|234", "13|24"]
LOG_DIR = PROJECT_ROOT / "logs" / "verify"


def is_zero_matrix(matrix: sp.Matrix) -> bool:
    """Return ``True`` if every entry of ``matrix`` simplifies to zero."""

    simplified = matrix.applyfunc(sp.simplify)
    for entry in simplified:
        if not entry.equals(0):
            return False
    return True


def first_nonzero_entry(matrix: sp.Matrix) -> tuple[int, int, sp.Expr] | None:
    """Return the first nonzero entry (row, col, value) after simplification."""

    simplified = matrix.applyfunc(sp.simplify)
    for row in range(simplified.rows):
        for col in range(simplified.cols):
            val = simplified[row, col]
            if not val.equals(0):
                return row, col, val
    return None


def _matrix_diff_stats(
    diff: sp.Matrix, *, show_diff_k: int
) -> tuple[int, list[tuple[int, int, sp.Expr]]]:
    """Return the nonzero count and a sample of mismatching entries."""

    count = 0
    samples: list[tuple[int, int, sp.Expr]] = []
    simplified = diff.applyfunc(sp.simplify)
    for row in range(simplified.rows):
        for col in range(simplified.cols):
            val = simplified[row, col]
            if not val.equals(0):
                count += 1
                if len(samples) < show_diff_k:
                    samples.append((row, col, val))
    return count, samples


def _falsify_matrix(
    payload: dict,
    *,
    falsify_mode: str,
    falsify_target: str,
) -> sp.Matrix:
    """Return a tampered reconstruction matrix for self-checking."""

    if falsify_mode != "add1":
        raise ValueError(f"Unsupported falsify mode: {falsify_mode}")

    if falsify_target == "pt_recon":
        pt_recon = payload.get("pt_recon")
        if pt_recon is None:
            raise ValueError("pt_recon is missing from verification payload")
        tampered = pt_recon.copy()
        tampered[0, 0] = sp.simplify(tampered[0, 0] + 1)
        return tampered

    if falsify_target == "blocks":
        blocks: list[Block] = payload.get("blocks", [])
        if not blocks:
            raise ValueError("blocks are missing from verification payload")

        tampered_blocks: list[Block] = []
        for idx, block in enumerate(blocks):
            matrix = block.matrix.copy()
            if idx == 0:
                matrix[0, 0] = sp.simplify(matrix[0, 0] + 1)
            tampered_blocks.append(Block(matrix=matrix, multiplicity=block.multiplicity))
        return reconstruct_direct_sum(tampered_blocks)

    raise ValueError(f"Unsupported falsify target: {falsify_target}")


def _falsify_struct_block(payload: dict, *, falsify_mode: str) -> sp.Matrix | None:
    """Tamper with a structural 2x2 block (used for the 13|24 cut)."""

    if falsify_mode != "add1":
        raise ValueError(f"Unsupported falsify mode: {falsify_mode}")

    blocks: list[Block] = payload.get("blocks", [])
    two_by_twos = [blk for blk in blocks if blk.matrix.shape == (2, 2)]
    if not two_by_twos:
        return None

    tampered_blocks: list[Block] = []
    tampered = False
    for blk in blocks:
        matrix = blk.matrix.copy()
        if not tampered and matrix.shape == (2, 2):
            matrix[0, 0] = sp.simplify(matrix[0, 0] + 1)
            tampered = True
        tampered_blocks.append(Block(matrix=matrix, multiplicity=blk.multiplicity))

    return reconstruct_direct_sum(tampered_blocks)


@dataclass
class SelfCheckResult:
    cut: str
    falsify_mode: str
    falsify_target: str
    status: str
    diff_nonzero_count: int
    sample_mismatches: list[tuple[int, int, sp.Expr]]
    message: str


def _build_parser() -> argparse.ArgumentParser:
    """Configure CLI arguments for running the verification pipeline."""
    parser = argparse.ArgumentParser(
        description="Verify PPT reconstruction for one or more bipartitions"
    )
    parser.add_argument(
        "--discover-index-map",
        choices=["13|24"],
        help="Discover and save an index map for the requested cut",
    )
    parser.add_argument(
        "--w-point",
        default="1,2,3,5/11",
        help=(
            "Comma-separated rational weights (a,b,c,d) with implicit normalization:"
            " (w4,w31,w22,w211)=(a,b,c,d)/(a+b+c+d)"
        ),
    )
    parser.add_argument(
        "--cut",
        choices=SUPPORTED_CUTS,
        help="Single cut to verify (backward-compatible)",
    )
    parser.add_argument(
        "--cuts",
        nargs="+",
        choices=SUPPORTED_CUTS,
        help="List of cuts to verify (defaults to all supported)",
    )
    parser.add_argument(
        "--fail-fast",
        action="store_true",
        help="Stop verification at the first failed cut",
    )
    parser.add_argument(
        "--allow-skip",
        action="store_true",
        help="Treat unimplemented cuts as SKIP instead of failure",
    )
    parser.add_argument(
        "--show-diff-k",
        type=int,
        default=10,
        help="Show the first K mismatching entries for a failing cut",
    )
    parser.add_argument(
        "--log-level",
        default="INFO",
        choices=["DEBUG", "INFO"],
        help="Logging verbosity",
    )
    parser.add_argument(
        "--format",
        default="text",
        choices=["text", "json"],
        help="Output format",
    )
    parser.add_argument(
        "--ineqs",
        action="store_true",
        help="Verify block-derived inequalities against the h.pdf formulas",
    )
    parser.add_argument(
        "--self-check",
        action="store_true",
        help="Run a tampered reconstruction to ensure mismatches are detected",
    )
    parser.add_argument(
        "--falsify-only",
        action="store_true",
        help="Skip the normal verification and only run the tampered version",
    )
    parser.add_argument(
        "--falsify-mode",
        default="add1",
        choices=["add1"],
        help="How to tamper with the reconstruction during self-checking",
    )
    parser.add_argument(
        "--falsify-target",
        default="pt_recon",
        choices=["pt_recon", "blocks"],
        help="Which reconstruction artifact to tamper with",
    )
    parser.add_argument(
        "--block-mode",
        default="diag",
        choices=["diag", "struct"],
        help="Block extraction mode (struct keeps 2x2 structure for 13|24)",
    )
    parser.add_argument(
        "--dump-block-sizes",
        action="store_true",
        help="Show the block-size histogram for each cut",
    )
    parser.add_argument(
        "--dump-scalars",
        action="store_true",
        help="Dump scalar (1x1) structural blocks for cut 13|24",
    )
    parser.add_argument(
        "--dump-charpoly",
        action="store_true",
        help="Print characteristic polynomials at the sample point",
    )
    parser.add_argument(
        "--dump-eigenvalues",
        action="store_true",
        help="Print eigenvalues (with multiplicities) at the sample point",
    )
    parser.add_argument(
        "--explain-spectrum",
        action="store_true",
        help="Explain how the spectrum relates to block diagonalization",
    )
    parser.add_argument(
        "--sample",
        default="preset:barycenter",
        help=(
            "Sample point for eigenvalue/charpoly dumps. Either a comma-separated"
            " list like 'w4=1/4,w31=1/4,w22=1/4,w211=1/4' or a preset such as"
            " preset:barycenter or preset:vertex:w4"
        ),
    )
    parser.add_argument(
        "--sanity-spectrum",
        action="store_true",
        help=(
            "Compare spectra at representative rational points against the analytic"
            " formulas quoted in the paper (sanity check only)"
        ),
    )
    return parser


def _choose_cuts(args: argparse.Namespace) -> List[str]:
    """Return the list of cuts requested by the user, defaulting to all."""
    if args.cuts:
        return list(dict.fromkeys(args.cuts))
    if args.cut:
        return [args.cut]
    return SUPPORTED_CUTS


def _parse_rational_point(text: str) -> tuple[sp.Rational, sp.Rational, sp.Rational, sp.Rational]:
    """Parse ``a,b,c,d`` into rationals that will be normalized as weights."""
    parts = [part.strip() for part in text.split(",") if part.strip()]
    if len(parts) != 4:
        raise ValueError("Expected four comma-separated rational weights")
    return tuple(sp.Rational(part) for part in parts)  # type: ignore[return-value]


def _parse_sample_point(text: str) -> tuple[sp.Rational, sp.Rational, sp.Rational, sp.Rational]:
    presets = {
        "preset:barycenter": (sp.Rational(1, 4), sp.Rational(1, 4), sp.Rational(1, 4), sp.Rational(1, 4)),
        "preset:vertex:w4": (sp.Rational(1), sp.Rational(0), sp.Rational(0), sp.Rational(0)),
        "preset:vertex:w31": (sp.Rational(0), sp.Rational(1), sp.Rational(0), sp.Rational(0)),
        "preset:vertex:w22": (sp.Rational(0), sp.Rational(0), sp.Rational(1), sp.Rational(0)),
        "preset:vertex:w211": (sp.Rational(0), sp.Rational(0), sp.Rational(0), sp.Rational(1)),
    }

    if text in presets:
        return presets[text]

    parts = {}
    for chunk in text.split(","):
        if not chunk.strip():
            continue
        if "=" not in chunk:
            raise ValueError("Expected key=value entries for sample point")
        key, value = chunk.split("=", 1)
        key = key.strip()
        if key not in {"w4", "w31", "w22", "w211"}:
            raise ValueError(f"Unknown weight name {key!r} in sample point")
        parts[key] = sp.Rational(value.strip())

    missing = {"w4", "w31", "w22", "w211"} - set(parts)
    if missing:
        raise ValueError(f"Missing weights in sample point: {', '.join(sorted(missing))}")

    return (parts["w4"], parts["w31"], parts["w22"], parts["w211"])


def _format_block_stats(stats: dict[str, int]) -> str:
    """Human-readable block summary for logging (e.g., ``2×1x1, 1×2x2``)."""
    if not stats:
        return "n/a"
    parts = [f"{count}×{label}" for label, count in sorted(stats.items())]
    return ", ".join(parts)


def _summarize_mismatches(mismatches: Iterable[tuple[int, int, sp.Expr]]) -> str:
    """Summarize mismatching entries by the size of their rational coefficients."""
    max_digits = 0
    for _, _, expr in mismatches:
        if isinstance(expr, sp.Rational):
            num, den = expr.as_numer_denom()
            max_digits = max(
                max_digits, len(str(abs(num))), len(str(abs(den)))
            )
    return f"max(|numerator|,|denominator|) digits: {max_digits}" if max_digits else ""


def _sample_weights(sample_point: tuple[sp.Rational, sp.Rational, sp.Rational, sp.Rational]) -> tuple[dict[str, sp.Rational], dict[sp.Symbol, sp.Rational]]:
    from young_simplex.verify import _weights_from_point

    weights = _weights_from_point(sample_point)
    w4, w31, w22, w211 = sp.symbols("w4 w31 w22 w211")
    subs = {w4: weights["4"], w31: weights["31"], w22: weights["22"], w211: weights["211"]}
    return weights, subs


def _dump_blocks(blocks: list, logger: logging.Logger) -> None:
    stats: dict[str, int] = {}
    for blk in blocks:
        label = f"{blk.matrix.rows}x{blk.matrix.cols}"
        stats[label] = stats.get(label, 0) + blk.multiplicity
    logger.info("  block sizes: %s", _format_block_stats({k: v for k, v in stats.items()}))


def _dump_charpoly(payload: dict, subs: dict[sp.Symbol, sp.Rational], logger: logging.Logger) -> None:
    pt_def = payload.get("pt_def")
    pt_recon = payload.get("pt_recon")
    if pt_def is None or pt_recon is None:
        return
    pt_def_eval = pt_def.subs(subs)
    pt_recon_eval = pt_recon.subs(subs)
    char_def = sp.factor(pt_def_eval.charpoly().as_expr())
    char_recon = sp.factor(pt_recon_eval.charpoly().as_expr())
    logger.info("  charpoly(pt_def):   %s", char_def)
    logger.info("  charpoly(pt_recon): %s", char_recon)
    if sp.simplify(char_def - char_recon) == 0:
        logger.info("  charpoly match: OK")
    else:
        logger.info("  charpoly match: mismatch")


def _dump_eigenvalues(payload: dict, subs: dict[sp.Symbol, sp.Rational], logger: logging.Logger) -> None:
    pt_def = payload.get("pt_def")
    if pt_def is None:
        return
    evaled = pt_def.subs(subs)
    eigen_map = evaled.eigenvals()
    entries = []
    for eig, mult in eigen_map.items():
        entries.append((sp.together(sp.cancel(eig)), int(mult)))
    entries.sort(key=lambda item: (sp.simplify(item[0]), item[1]))
    logger.info("  eigenvalues:")
    for eig, mult in entries:
        logger.info("    %s (x%d)", eig, mult)


def _charpoly_from_eigen_map(eigen_map: dict[sp.Expr, int]) -> sp.Expr:
    """Return the characteristic polynomial from an eigenvalue mapping."""

    t = sp.symbols("t")
    poly = sp.Integer(1)
    for eig, mult in eigen_map.items():
        poly *= (t - eig) ** mult
    return sp.expand(poly)


def _eigen_match_multiplicities(
    eigen_map: dict[sp.Expr, int], expected_exprs: list[sp.Expr]
) -> tuple[dict[int, int], list[sp.Expr]]:
    """Match eigenvalues against expected expressions and count multiplicities."""

    counts: dict[int, int] = {idx: 0 for idx in range(len(expected_exprs))}
    unmatched: list[sp.Expr] = []
    for eig, mult in eigen_map.items():
        found = False
        for idx, exp_expr in enumerate(expected_exprs):
            if sp.simplify(eig - exp_expr) == 0:
                counts[idx] += mult
                found = True
                break
        if not found:
            unmatched.append(eig)
    return counts, unmatched


def _sanity_check_charpoly_12_34(
    subs: dict[sp.Symbol, sp.Rational], sample_label: str, logger: logging.Logger
) -> None:
    """Compare the PT spectrum with the paper formulas at sample points."""

    # This check compares the spectrum with analytic formulas from the paper at
    # representative rational points for human confidence.

    t = sp.symbols("t")
    payload = verify_cut("12|34")
    pt_def = payload.get("pt_def")
    if pt_def is None:
        return
    pt_eval = pt_def.subs(subs)
    eigen_map = pt_eval.eigenvals()
    paper_exprs = [
        sp.together(sp.cancel(expr.subs(subs)))
        for expr in f_exprs(sp.symbols("w4 w31 w22 w211"))
    ]
    counts, unmatched = _eigen_match_multiplicities(eigen_map, paper_exprs)

    char_code = sp.factor(pt_eval.charpoly(t).as_expr())
    char_paper = sp.factor(
        _charpoly_from_eigen_map(
            {(paper_exprs[idx]): mult for idx, mult in counts.items() if mult}
        )
    )

    logger.info("[sanity-check 12|34]")
    logger.info("  sample: %s", sample_label)
    if unmatched:
        logger.info("  charpoly: FAIL (unmatched eigenvalues: %s)", unmatched)
        return
    if sp.simplify(char_code - char_paper) == 0:
        logger.info("  charpoly: MATCH")
    else:
        logger.info("  charpoly: FAIL")


def _sanity_check_charpoly_1_234(
    subs: dict[sp.Symbol, sp.Rational], sample_label: str, logger: logging.Logger
) -> None:
    t = sp.symbols("t")
    payload = verify_cut("1|234")
    pt_def = payload.get("pt_def")
    if pt_def is None:
        return
    pt_eval = pt_def.subs(subs)
    char_code = sp.factor(pt_eval.charpoly(t).as_expr())

    multiplicities = [6, 30, 3, 24, 12, 6]
    paper_exprs = [
        sp.together(sp.cancel(expr.subs(subs)))
        for expr in g_exprs(sp.symbols("w4 w31 w22 w211"))
    ]
    eigen_map = {expr: mult for expr, mult in zip(paper_exprs, multiplicities)}
    char_paper = sp.factor(_charpoly_from_eigen_map(eigen_map))

    logger.info("[sanity-check 1|234]")
    logger.info("  sample: %s", sample_label)
    if sp.simplify(char_code - char_paper) == 0:
        logger.info("  charpoly: MATCH")
    else:
        logger.info("  charpoly: FAIL")


def _sanity_check_charpoly_13_24(
    subs: dict[sp.Symbol, sp.Rational], sample_label: str, logger: logging.Logger
) -> None:
    t = sp.symbols("t")
    payload = verify_cut("13|24", block_mode="struct")
    blocks = payload.get("blocks", [])
    two_by_twos = [blk for blk in blocks if blk.matrix.shape == (2, 2)]
    if not two_by_twos:
        logger.info("[sanity-check 13|24]")
        logger.info("  block: 2x2")
        logger.info("  charpoly: FAIL (no structural block found)")
        return

    block_eval = two_by_twos[0].matrix.subs(subs)
    char_code = sp.factor(block_eval.charpoly(t).as_expr())
    w4, w31 = sp.symbols("w4 w31")
    trace_paper = sp.together(sp.cancel((w4 + w31).subs(subs)))
    det_paper = sp.together(sp.cancel((w4 * w31).subs(subs)))
    char_paper = sp.factor(t**2 - trace_paper * t + det_paper)

    logger.info("[sanity-check 13|24]")
    logger.info("  block: 2x2")
    logger.info("  sample: %s", sample_label)
    if sp.simplify(char_code - char_paper) == 0:
        logger.info("  charpoly: MATCH")
    else:
        logger.info("  charpoly: FAIL")


def _dump_inequalities_for_cut(cut: str, block_mode: str, logger: logging.Logger) -> None:
    logger.info("[ineqs] cut=%s block_mode=%s", cut, block_mode)
    blocks = get_blocks_for_cut(cut, block_mode=block_mode)  # type: ignore[arg-type]
    ineqs = ppt_inequalities_from_blocks(blocks)
    w4, w31, w22, w211 = sp.symbols("w4 w31 w22 w211")
    elim_map = {w211: 1 - w4 - w31 - w22}
    logger.info("  %-6s %s", "name", "a_j(w) with w211 eliminated")
    for idx, expr in enumerate(ineqs, start=1):
        simplified = sp.together(sp.cancel(expr.subs(elim_map)))
        logger.info("  a%-5d %s", idx, simplified)


def _configure_logging(log_level: str) -> tuple[logging.Logger, pathlib.Path]:
    """Create a stdout + file logger so readers can follow every step."""
    logger = logging.getLogger("verify_all")
    logger.handlers.clear()
    logger.setLevel(getattr(logging, log_level))

    formatter = logging.Formatter("%(message)s")
    stream_handler = logging.StreamHandler(sys.stdout)
    stream_handler.setFormatter(formatter)
    logger.addHandler(stream_handler)

    timestamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
    log_path = LOG_DIR / f"verify_all_{timestamp}.log"
    log_path.parent.mkdir(parents=True, exist_ok=True)
    file_handler = logging.FileHandler(log_path, mode="w", encoding="utf-8")
    file_handler.setFormatter(formatter)
    logger.addHandler(file_handler)

    return logger, log_path


def _print_cut_intro(cut: str, block_mode: str, logger: logging.Logger) -> None:
    """Explain the verification steps for a single cut before running them."""
    logger.info(f"[cut={cut}] START")
    logger.info("  - building rho(w) from exact definitions")
    logger.info("  - PT_def := rho(w)^{T_X} (computational basis)")
    logger.info("  - PT_bd  := P^{-1} * PT_def * P (block-diagonal basis)")
    if cut == "13|24":
        logger.info("  - PT_bd  := reuse saved diagonalizer P13_24 and index map")
        if block_mode == "struct":
            logger.info("  - block mode 'struct' groups diagonal entries into 2x2 slices")
    logger.info("  - PT_recon := direct_sum(blocks)")
    # ``diff==0`` here means the reconstructed PT and the definition coincide as
    # exact symbolic matrices, not just numerically. A nonzero entry would mark
    # a disagreement in the derivation.
    logger.info("  - diff := PT_bd - PT_recon")
    # Block extraction is the step where the sparse PT matrix is partitioned
    # into independent submatrices. Knowing the counts and sizes is enough to
    # justify checking each block separately.
    logger.info("  - block extraction: detected blocks (counts, sizes)")
    # Everything is evaluated with rationals; if a float appeared, the check
    # would lose its mathematical guarantees.
    logger.info("  - comparison: exact algebra (no floats)")


def _print_cut_outcome(
    result: VerificationResult, show_diff_k: int, logger: logging.Logger
) -> None:
    """Render the outcome of a single-cut verification for humans."""
    header = f"[cut={result.cut}] {result.status}"
    detail = f" ({result.message})" if result.message else ""
    logger.info(f"{header}{detail}")

    block_details = _format_block_stats(result.block_stats)
    if block_details != "n/a":
        logger.info(f"    blocks: {block_details}")
    if result.dim:
        logger.info(f"    dim: {result.dim}")
    logger.info(
        "    diff stats: nnz=%s, max_den_digits=%s, float_check=%s",
        result.diff_nonzero_count,
        result.diff_max_denominator_digits,
        "OK" if result.float_count == 0 else f"{result.float_count} floats",
    )

    if result.status == "FAIL" and result.message.startswith("NONZERO_DIFF"):
        logger.info(f"    mismatches: {result.diff_nonzero_count}")
        summary = _summarize_mismatches(result.sample_mismatches)
        if summary:
            logger.info(f"    {summary}")
        for (row, col, expr) in result.sample_mismatches[:show_diff_k]:
            simplified = sp.together(sp.cancel(expr))
            logger.info(f"    ({row},{col}) -> {expr}")
            if simplified != expr:
                logger.info(f"      simplified: {simplified}")
    elif result.status == "FAIL":
        logger.info(f"    reason: {result.message}")
    elif result.status == "SKIP":
        logger.info(f"    skipped: {result.message}")


def _print_self_check_outcome(
    result: SelfCheckResult, show_diff_k: int, logger: logging.Logger
) -> None:
    header = f"[self-check cut={result.cut}] {result.status}"
    detail = f" ({result.message})" if result.message else ""
    logger.info(f"{header}{detail}")
    logger.info(
        "    falsify: target=%s mode=%s", result.falsify_target, result.falsify_mode
    )
    logger.info("    diff stats: nnz=%s", result.diff_nonzero_count)

    if result.diff_nonzero_count and result.status == "PASS":
        for row, col, expr in result.sample_mismatches[:show_diff_k]:
            simplified = sp.together(sp.cancel(expr))
            logger.info(f"    ({row},{col}) -> {expr}")
            if simplified != expr:
                logger.info(f"      simplified: {simplified}")


def _print_summary(results: List[VerificationResult], logger: logging.Logger) -> None:
    """Show a compact table summarizing every requested cut."""
    logger.info("\nCUT     STATUS   DIM   BLOCKS         FLOATS   DIFF_NNZ   MAX_DEN   DETAILS")
    for res in results:
        blocks = _format_block_stats(res.block_stats)
        details = res.message
        dim = res.dim if res.dim else "-"
        logger.info(
            f"{res.cut:<6} {res.status:<7} {dim:<5} {blocks:<13} {res.float_count:<7} "
            f"{res.diff_nonzero_count:<9} {res.diff_max_denominator_digits:<9} {details}"
        )


def _print_self_check_summary(
    results: list[SelfCheckResult], logger: logging.Logger
) -> None:
    if not results:
        return
    logger.info("\nSELF-CHECK CUT   STATUS   DIFF_NNZ   DETAILS")
    for res in results:
        logger.info(
            f"{res.cut:<11} {res.status:<7} {res.diff_nonzero_count:<9} {res.message}"
        )


def _run_self_check(
    cut: str,
    *,
    block_mode: str,
    falsify_mode: str,
    falsify_target: str,
    show_diff_k: int,
) -> SelfCheckResult:
    try:
        payload = verify_cut(cut, block_mode=block_mode)
        pt_bd = payload.get("pt_bd")
        if pt_bd is None:
            raise ValueError("pt_bd is missing from verification payload")

        tampered = _falsify_matrix(
            payload, falsify_mode=falsify_mode, falsify_target=falsify_target
        )
        diff = pt_bd - tampered
        diff_nonzero_count, sample_mismatches = _matrix_diff_stats(
            diff, show_diff_k=show_diff_k
        )
        status = "PASS" if diff_nonzero_count > 0 else "FAIL"
        message = "tamper detected" if status == "PASS" else "tamper undetected"
        return SelfCheckResult(
            cut=cut,
            falsify_mode=falsify_mode,
            falsify_target=falsify_target,
            status=status,
            diff_nonzero_count=diff_nonzero_count,
            sample_mismatches=sample_mismatches,
            message=message,
        )
    except Exception as exc:  # pragma: no cover - passthrough to CLI
        return SelfCheckResult(
            cut=cut,
            falsify_mode=falsify_mode,
            falsify_target=falsify_target,
            status="FAIL",
            diff_nonzero_count=0,
            sample_mismatches=[],
            message=f"EXCEPTION: {exc}",
        )


def _run_struct_block_self_check(
    *, show_diff_k: int, falsify_mode: str
) -> SelfCheckResult:
    """Tamper with a 2x2 structural block for the 13|24 cut."""

    cut = "13|24"
    try:
        payload = verify_cut(cut, block_mode="struct")
        pt_bd = payload.get("pt_bd")
        if pt_bd is None:
            raise ValueError("pt_bd is missing from verification payload")

        tampered = _falsify_struct_block(payload, falsify_mode=falsify_mode)
        if tampered is None:
            return SelfCheckResult(
                cut=cut,
                falsify_mode=falsify_mode,
                falsify_target="blocks",
                status="SKIP",
                diff_nonzero_count=0,
                sample_mismatches=[],
                message="no 2x2 structural block",
            )

        diff = pt_bd - tampered
        diff_nonzero_count, sample_mismatches = _matrix_diff_stats(
            diff, show_diff_k=show_diff_k
        )
        status = "PASS" if diff_nonzero_count > 0 else "FAIL"
        message = "tamper detected" if status == "PASS" else "tamper undetected"
        return SelfCheckResult(
            cut=cut,
            falsify_mode=falsify_mode,
            falsify_target="blocks",
            status=status,
            diff_nonzero_count=diff_nonzero_count,
            sample_mismatches=sample_mismatches,
            message=message,
        )
    except Exception as exc:  # pragma: no cover - passthrough to CLI
        return SelfCheckResult(
            cut=cut,
            falsify_mode=falsify_mode,
            falsify_target="blocks",
            status="FAIL",
            diff_nonzero_count=0,
            sample_mismatches=[],
            message=f"EXCEPTION: {exc}",
        )


def main() -> None:
    """Entry point used by ``python -m young_simplex.cli.verify_all``."""
    args = _build_parser().parse_args()
    logger, log_path = _configure_logging(args.log_level)
    logger.info("[log] writing to %s", log_path)

    if args.discover_index_map:
        if args.discover_index_map != "13|24":
            raise ValueError("Only the 13|24 cut is supported for index map discovery")
        w_point = _parse_rational_point(args.w_point)
        result = discover_index_map_13_24(w_point)

        histogram: dict[int, int] = {}
        for block in result.index_map:
            histogram[len(block)] = histogram.get(len(block), 0) + 1

        target = PROJECT_ROOT / "src" / "young_simplex" / "assets" / "index_map_13_24.py"
        target.parent.mkdir(parents=True, exist_ok=True)
        payload = "# Auto-generated by young_simplex.cli.verify_all\n\n"
        payload += "INDEX_MAP_13_24: tuple[tuple[int, ...], ...] = "
        payload += repr(result.index_map)
        payload += "\n__all__ = [\"INDEX_MAP_13_24\"]\n"
        target.write_text(payload)

        logger.info("[discover-index-map] cut=13|24")
        logger.info("  point: %s -> %s", args.w_point, tuple(map(str, result.point)))
        logger.info("  det(P): %s", sp.simplify(result.det_P))
        logger.info("  blocks: %s", len(result.index_map))
        logger.info("  histogram: %s", histogram)
        preview = ", ".join(str(block) for block in result.index_map[:10])
        logger.info("  first blocks: %s", preview)
        return

    sample_point = _parse_sample_point(args.sample)

    if args.ineqs and args.cuts:
        for cut in _choose_cuts(args):
            if cut == "13|24":
                result = verify_crossing_det_inequality(logger)
                log_cross_result(result, logger)
            else:
                _dump_inequalities_for_cut(cut, args.block_mode, logger)
        return
    if args.ineqs:
        cut_results = verify_expected_inequalities(logger=logger)
        has_fail = any(res.status == "FAIL" for res in cut_results)
        if has_fail:
            sys.exit(1)
        return

    cuts = _choose_cuts(args)
    results: List[VerificationResult] = []
    self_check_results: list[SelfCheckResult] = []

    _weights, subs = _sample_weights(sample_point)
    sample_label = args.sample.replace("preset:", "")
    do_self_check = args.self_check or args.falsify_only
    stop_early = False

    for cut in cuts:
        if not args.falsify_only:
            _print_cut_intro(cut, args.block_mode, logger)
            result = run_verification(
                cut, block_mode=args.block_mode, show_diff_k=args.show_diff_k
            )
            results.append(result)
            _print_cut_outcome(result, show_diff_k=args.show_diff_k, logger=logger)

            if (
                args.dump_block_sizes
                or args.dump_charpoly
                or args.dump_eigenvalues
                or args.explain_spectrum
                or (args.dump_scalars and cut == "13|24")
            ):
                payload = verify_cut(cut, block_mode=args.block_mode)
                if args.dump_block_sizes:
                    _dump_blocks(payload.get("blocks", []), logger)
                if args.dump_charpoly:
                    _dump_charpoly(payload, subs, logger)
                if args.dump_eigenvalues:
                    _dump_eigenvalues(payload, subs, logger)
                if args.explain_spectrum:
                    logger.info("  spectrum explanation: PT_def and PT_recon are similar via the saved P, so eigenvalues coincide with block entries evaluated at the sample point.")
                if args.dump_scalars and cut == "13|24":
                    dump_scalar_blocks_for_crossing(logger)

            if args.fail_fast and result.status != "PASS":
                stop_early = True
                break

        if do_self_check and not stop_early:
            self_result = _run_self_check(
                cut,
                block_mode=args.block_mode,
                falsify_mode=args.falsify_mode,
                falsify_target=args.falsify_target,
                show_diff_k=args.show_diff_k,
            )
            self_check_results.append(self_result)
            _print_self_check_outcome(
                self_result, show_diff_k=args.show_diff_k, logger=logger
            )
            if args.fail_fast and self_result.status == "FAIL":
                stop_early = True
                break

            if cut == "13|24" and not stop_early:
                struct_self = _run_struct_block_self_check(
                    show_diff_k=args.show_diff_k, falsify_mode=args.falsify_mode
                )
                self_check_results.append(struct_self)
                _print_self_check_outcome(
                    struct_self, show_diff_k=args.show_diff_k, logger=logger
                )

                if args.fail_fast and struct_self.status == "FAIL":
                    stop_early = True
                    break

    if args.sanity_spectrum:
        logger.info("")
        logger.info("[sanity] comparing spectra with analytic formulas")
        for cut in cuts:
            if cut == "12|34":
                _sanity_check_charpoly_12_34(subs, sample_label, logger)
            elif cut == "1|234":
                _sanity_check_charpoly_1_234(subs, sample_label, logger)
            elif cut == "13|24":
                _sanity_check_charpoly_13_24(subs, sample_label, logger)

    if args.format == "json":
        if self_check_results:
            payload: dict[str, object] = {}
            if results:
                payload["verification"] = [asdict(res) for res in results]
            payload["self_check"] = [asdict(res) for res in self_check_results]
        else:
            payload = [asdict(res) for res in results]
        logger.info(json.dumps(payload, default=str, indent=2))
    else:
        if results:
            _print_summary(results, logger)
        if self_check_results:
            _print_self_check_summary(self_check_results, logger)

    has_fail = any(res.status == "FAIL" for res in results)
    has_skip = any(res.status == "SKIP" for res in results)
    self_check_fail = any(res.status == "FAIL" for res in self_check_results)
    if args.falsify_only:
        sys.exit(1)
    if has_fail or self_check_fail or (has_skip and not args.allow_skip):
        sys.exit(1)


if __name__ == "__main__":
    main()
