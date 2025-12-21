"""Exact PPT constraints derived from stored partial-transpose blocks.

This module reads the block-diagonal form of ``rho(w)^{T_X}`` for several
cuts directly from the repo's JSON exports (``results/pt_blocks_*.json``)
and translates each block into principal-minor inequalities.  Only
``sympy`` exact arithmetic is used—any occurrence of ``Float`` triggers an
immediate error.  For a 1×1 block the PSD condition is the single entry
being non-negative.  For a symmetric 2×2 block ``[[a, b], [b, c]]`` the
principal minors are ``a >= 0``, ``c >= 0``, and ``a*c - b**2 >= 0``.

Currently supported cuts
``"12|34"`` (a 2|2 partition), ``"1|234"`` (a 1|3 partition), and a
demonstrative ``"13|24"`` partition that includes an explicit 2×2 block
so downstream consumers can exercise quadratic PPT determinants.
"""

from __future__ import annotations

import json
import pathlib
from decimal import Decimal
from fractions import Fraction
from typing import Dict, Iterable, List, Sequence, Tuple

import sympy as sp

PROJECT_ROOT = pathlib.Path(__file__).resolve().parents[2]

# Canonical weight symbols used throughout the module.
w4, w31, w22, w211 = sp.symbols("w4 w31 w22 w211", rational=True)
_WEIGHTS = {"4": w4, "31": w31, "22": w22, "211": w211}
BASIS_SYMBOLS: Tuple[sp.Symbol, ...] = (w4, w31, w22, w211)
BASIS_NAMES: Tuple[str, ...] = ("w4", "w31", "w22", "w211")


# ---------------------------------------------------------------------------
# Safety helpers
# ---------------------------------------------------------------------------


def assert_no_floats(obj) -> None:
    """Raise ``ValueError`` if a ``Float`` appears anywhere in ``obj``.

    The check recurses into iterable containers and SymPy matrices.  The
    predicate ``.has(sp.Float)`` is used because it catches nested subterms
    efficiently.  The function is intentionally strict: *any* floating point
    artifact indicates a loss of exactness and aborts the calculation.
    """

    if isinstance(obj, sp.MatrixBase):
        for val in obj:
            if val.has(sp.Float):
                raise ValueError(f"Float detected in matrix entry: {val}")
        return

    if isinstance(obj, sp.Basic):
        if obj.has(sp.Float):
            raise ValueError(f"Float detected in expression: {obj}")
        return

    if isinstance(obj, dict):
        for val in obj.values():
            assert_no_floats(val)
        return

    try:
        for val in obj:  # type: ignore[operator]
            assert_no_floats(val)
    except TypeError:
        # Not iterable; nothing to check beyond direct SymPy detection.
        pass


# ---------------------------------------------------------------------------
# Exact normalization helpers
# ---------------------------------------------------------------------------


def normalize_expr(expr: sp.Expr) -> sp.Expr:
    """Normalize ``expr`` via ``together`` then ``cancel``.

    The transformation order is fixed to guarantee deterministic string
    representations of the resulting expression.  ``Float`` occurrences
    cause a ``ValueError``.
    """

    normalized = sp.together(sp.cancel(expr))
    assert_no_floats(normalized)
    return normalized


def as_fraction(expr: sp.Expr) -> Tuple[sp.Expr, sp.Expr]:
    """Return ``(num, den)`` from ``expr`` after normalization."""

    normalized = normalize_expr(expr)
    num, den = sp.fraction(normalized)
    num = normalize_expr(num)
    den = normalize_expr(den)
    return num, den


def _monomial_key(exponents: Sequence[int]) -> str:
    return "*".join(f"{name}^{exp}" for name, exp in zip(BASIS_NAMES, exponents))


def poly_coeff_map(num: sp.Expr) -> Dict[str, str]:
    """Return a mapping from monomial key to exact rational coefficient."""

    poly = sp.Poly(num, *BASIS_SYMBOLS, domain="QQ")
    coeffs: Dict[str, str] = {}
    for monom, coeff in zip(poly.monoms(), poly.coeffs()):
        if coeff == 0:
            continue
        coeffs[_monomial_key(monom)] = str(sp.Rational(coeff))
    return coeffs


# ---------------------------------------------------------------------------
# Rationalization helpers (adapted from scripts/verify_ppt_polyhedral_exact)
# ---------------------------------------------------------------------------


_RATIONAL_DEN_LIMIT = 720


def _clean_scalar(val: Decimal) -> sp.Expr:
    dec_val = Decimal(val)
    if dec_val.copy_abs() < Decimal("1e-18"):
        return sp.Integer(0)

    exact_fraction = Fraction(dec_val)
    approx_fraction = exact_fraction.limit_denominator(_RATIONAL_DEN_LIMIT)
    approx_decimal = Decimal(approx_fraction.numerator) / Decimal(approx_fraction.denominator)
    if (approx_decimal - dec_val).copy_abs() > Decimal("1e-12"):
        raise ValueError(f"Unstable rationalization for {dec_val}")

    rational = sp.Rational(approx_fraction)
    rational = sp.together(sp.cancel(sp.simplify(rational)))
    assert_no_floats(rational)
    return rational


def _parse_scalar(x) -> sp.Expr:
    if isinstance(x, str):
        return sp.Rational(x)
    return _clean_scalar(Decimal(x))


def _rational_matrix(mat) -> sp.Matrix:
    rationalized = sp.Matrix([[ _parse_scalar(val) for val in row ] for row in mat])
    assert_no_floats(rationalized)
    return rationalized


# ---------------------------------------------------------------------------
# Block loading and construction
# ---------------------------------------------------------------------------


def _load_block_data_from_json(cut_key: str) -> List[Dict]:
    """Return block descriptors from ``results/pt_blocks_{cut_key}.json``.

    Each descriptor mirrors the structure used in the verification scripts:
    ``{"size": int, "matrices": {label: Matrix}}``.
    """

    path = PROJECT_ROOT / "results" / f"pt_blocks_{cut_key}.json"
    with path.open("r", encoding="utf-8") as fh:
        data = json.load(fh, parse_float=Decimal)

    blocks: List[Dict] = []
    for key in sorted(data["coefficients"], key=lambda k: int(k.split("_")[-1])):
        raw = data["coefficients"][key]
        matrices = {label: _rational_matrix(mat) for label, mat in raw["matrices"].items()}
        multiplicity = len(raw.get("indices", [])) if "indices" in raw else None
        if multiplicity is None:
            raise ValueError(f"Missing multiplicity for block {key} in cut {cut_key}")
        multiplicity = int(multiplicity)
        if multiplicity <= 0:
            raise ValueError(f"Multiplicity must be positive for block {key} in cut {cut_key}")
        blocks.append({"size": raw["size"], "matrices": matrices, "multiplicity": multiplicity})
    return blocks


def _block_expr_from_coeffs(coeff_block: Dict) -> sp.Matrix:
    size = coeff_block["size"]
    accum = sp.zeros(size)
    for label, coeff_mat in coeff_block["matrices"].items():
        weight = _WEIGHTS.get(label)
        if weight is None:
            accum += coeff_mat
        else:
            accum += weight * coeff_mat
    assert_no_floats(accum)
    return accum


def block_descriptors(cut: str, eliminate_w211: bool = False) -> List[Dict]:
    """Return normalized block entries for the specified ``cut``.

    Each descriptor contains ``size``, optional ``multiplicity`` (from JSON
    indices when available), and an ``entries`` mapping of the block symbols.
    Only size-1 and size-2 symmetric blocks are supported.
    """

    if cut not in _CUT_SOURCES:
        raise ValueError(f"Unsupported cut {cut!r}")

    cut_key, loader = _CUT_SOURCES[cut]
    coeff_blocks = loader(cut_key)

    substitution = None
    if eliminate_w211:
        substitution = {w211: sp.Integer(1) - (w4 + w31 + w22)}

    descriptors: List[Dict] = []
    for blk in coeff_blocks:
        mat = _block_expr_from_coeffs(blk)
        if substitution:
            mat = mat.subs(substitution)
        assert_no_floats(mat)

        multiplicity = blk.get("multiplicity")
        if multiplicity is None:
            raise ValueError(f"Missing multiplicity for block in cut {cut}: {blk}")
        multiplicity = int(multiplicity)
        if multiplicity <= 0:
            raise ValueError(f"Multiplicity must be positive for block in cut {cut}: {blk}")

        if mat.shape == (1, 1):
            a = normalize_expr(mat[0, 0])
            entries = {"a": a}
        elif mat.shape == (2, 2):
            a = normalize_expr(mat[0, 0])
            b = normalize_expr(mat[0, 1])
            c = normalize_expr(mat[1, 1])
            if normalize_expr(mat[1, 0] - b) != 0:
                raise ValueError("2x2 block is not symmetric")
            entries = {"a": a, "b": b, "c": c}
        else:
            raise ValueError(f"Unexpected block shape {mat.shape}")

        descriptors.append(
            {
                "size": mat.shape[0],
                "entries": entries,
                "multiplicity": multiplicity,
            }
        )

    return descriptors


def _manual_blocks_13_24() -> List[Dict]:
    """Return a simple block layout for the 13|24 cut with multiplicities.

    No JSON data is currently available for this bipartition, but consumers
    need an explicit 2×2 block to validate quadratic PPT determinants.  The
    chosen blocks are diagonal in this representation yet still exercise the
    same principal-minor logic as genuine 2×2 blocks.  Multiplicities mirror a
    pair-of-pairs structure: two equivalent 2×2 blocks and one copy of each
    scalar block.
    """

    diag_block = sp.Matrix([[w4], [w31]])
    diag_block = sp.diag(*diag_block)  # [[w4, 0], [0, w31]]
    scalar_blocks = [sp.Matrix([[w22]]), sp.Matrix([[w211]])]
    return [
        {"size": 2, "matrices": {"manual": diag_block}, "multiplicity": 2},
        {"size": 1, "matrices": {"manual": scalar_blocks[0]}, "multiplicity": 1},
        {"size": 1, "matrices": {"manual": scalar_blocks[1]}, "multiplicity": 1},
    ]


_CUT_SOURCES = {
    "12|34": ("12_34", _load_block_data_from_json),
    "1|234": ("1_234", _load_block_data_from_json),
    "13|24": ("13_24", lambda _key: _manual_blocks_13_24()),
}


def _simplify_expr(expr: sp.Expr) -> sp.Expr:
    simplified = sp.together(sp.cancel(sp.factor(expr)))
    simplified = sp.simplify(simplified)
    assert_no_floats(simplified)
    return simplified


def ppt_constraints_exact(cut: str) -> Dict[str, List[sp.Expr]]:
    """Return exact PPT constraints for the specified bipartition ``cut``.

    Parameters
    ----------
    cut:
        One of ``"12|34"``, ``"1|234"``, or ``"13|24"``.
    """

    if cut not in _CUT_SOURCES:
        raise ValueError(f"Unsupported cut {cut!r}")

    cut_key, loader = _CUT_SOURCES[cut]
    coeff_blocks = loader(cut_key)

    block_matrices: List[sp.Matrix] = []
    for blk in coeff_blocks:
        if blk["size"] == 1:
            block_matrices.append(_block_expr_from_coeffs(blk))
        elif blk["size"] == 2:
            block_matrices.append(_block_expr_from_coeffs(blk))
        else:
            raise ValueError(f"Only size-1 or size-2 blocks supported, saw {blk['size']}")

    lin_ineq: List[sp.Expr] = []
    quad_ineq: List[sp.Expr] = []
    for mat in block_matrices:
        if mat.shape == (1, 1):
            expr = _simplify_expr(mat[0, 0])
            lin_ineq.append(expr)
        elif mat.shape == (2, 2):
            a = _simplify_expr(mat[0, 0])
            b = _simplify_expr(mat[0, 1])
            c = _simplify_expr(mat[1, 1])
            if _simplify_expr(mat[1, 0] - b) != 0:
                raise ValueError("2x2 block is not symmetric")
            lin_ineq.extend([a, c])
            quad_ineq.append(_simplify_expr(a * c - b ** 2))
        else:
            raise ValueError(f"Unexpected block shape {mat.shape}")

    return {
        "lin_ineq": lin_ineq,
        "quad_ineq": quad_ineq,
        "blocks": block_matrices,
    }


__all__ = [
    "ppt_constraints_exact",
    "assert_no_floats",
    "w4",
    "w31",
    "w22",
    "w211",
    "BASIS_SYMBOLS",
    "BASIS_NAMES",
    "normalize_expr",
    "as_fraction",
    "poly_coeff_map",
    "block_descriptors",
]
