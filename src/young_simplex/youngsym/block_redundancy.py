"""Helpers for grouping PT-derived inequalities by redundant expressions."""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, Iterable, List, Mapping, Sequence, Tuple

import sympy as sp

from young_simplex.youngsym import ppt_conditions as pc


_LOCAL_SYMBOLS = dict(zip(pc.BASIS_NAMES, pc.BASIS_SYMBOLS))


# ---------------------------------------------------------------------------
# Canonicalization
# ---------------------------------------------------------------------------


_LINEAR_MONOMS: Tuple[Tuple[int, ...], ...] = (
    (1, 0, 0, 0),  # w4
    (0, 1, 0, 0),  # w31
    (0, 0, 1, 0),  # w22
    (0, 0, 0, 1),  # w211
    (0, 0, 0, 0),  # constant
)


def _integer_vector(expr: sp.Expr) -> Tuple[int, ...]:
    """Return an integer coefficient vector scaled up to clear denominators."""

    expr = pc.normalize_expr(expr)
    poly = sp.Poly(expr, *pc.BASIS_SYMBOLS, domain="QQ")
    coeffs_dict = poly.as_dict()
    coeffs = [sp.Rational(coeffs_dict.get(monom, 0)) for monom in _LINEAR_MONOMS]

    lcm = 1
    for coeff in coeffs:
        lcm = sp.ilcm(lcm, int(coeff.q))

    scaled = [int(coeff * lcm) for coeff in coeffs]
    nonzero = [abs(val) for val in scaled if val != 0]
    if nonzero:
        gcd = nonzero[0]
        for val in nonzero[1:]:
            gcd = sp.igcd(gcd, val)
        scaled = [int(val // gcd) for val in scaled]

    for val in scaled:
        if val != 0:
            if val < 0:
                scaled = [-1 * v for v in scaled]
            break

    return tuple(scaled)


def canonical_linear(expr: sp.Expr) -> Tuple[Tuple[int, ...], sp.Expr]:
    """Return ``(coeff_vector, canonical_expr)`` up to positive rational scaling."""

    vector = _integer_vector(expr)
    terms: List[sp.Expr] = []
    for coeff, symbol in zip(vector, (*pc.BASIS_SYMBOLS, sp.Integer(1))):
        if coeff:
            terms.append(sp.Rational(coeff) * symbol)
    canonical_expr = pc.normalize_expr(sum(terms)) if terms else sp.Integer(0)
    return vector, canonical_expr


# ---------------------------------------------------------------------------
# Redundancy table construction
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Occurrence:
    cut: str
    block_id: str
    multiplicity: int


@dataclass
class RedundancyRow:
    canonical_expr: sp.Expr
    coeff_vector: Tuple[int, ...]
    occurrences: List[Occurrence] = field(default_factory=list)


def _load_jsonl(path: Path) -> Iterable[Mapping]:
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            yield json.loads(line)


def _coerce_expr(expr_str: str) -> sp.Expr:
    expr = sp.sympify(expr_str, rational=True, locals=_LOCAL_SYMBOLS)
    pc.assert_no_floats(expr)
    return pc.normalize_expr(expr)


def build_table(records: Sequence[Mapping]) -> List[RedundancyRow]:
    """Group block-derived inequalities by expression up to scaling."""

    grouped: Dict[Tuple[int, ...], RedundancyRow] = {}
    for rec in records:
        if rec.get("source_kind") != "generated_from_blocks":
            continue

        multiplicity = int(rec["multiplicity"])
        if multiplicity <= 0:
            raise ValueError(f"Multiplicity must be positive, saw {multiplicity} in {rec}")

        expr = _coerce_expr(rec["expr"])
        coeff_vector, canonical_expr = canonical_linear(expr)

        row = grouped.setdefault(
            coeff_vector,
            RedundancyRow(canonical_expr=canonical_expr, coeff_vector=coeff_vector),
        )
        row.occurrences.append(
            Occurrence(
                cut=str(rec["cut"]),
                block_id=str(rec["block_id"]),
                multiplicity=multiplicity,
            )
        )

    for row in grouped.values():
        row.occurrences.sort(key=lambda occ: (occ.cut, occ.block_id))

    return [grouped[key] for key in sorted(grouped)]


def build_table_from_logs(log_dir: Path) -> List[RedundancyRow]:
    paths = sorted(log_dir.glob("ppt_ineq_coeffs_*.jsonl"))
    records: List[Mapping] = []
    for path in paths:
        records.extend(_load_jsonl(path))
    return build_table(records)


def serialize_table(rows: Sequence[RedundancyRow]) -> List[Dict]:
    payload: List[Dict] = []
    for row in rows:
        payload.append(
            {
                "canonical_expr": str(row.canonical_expr),
                "coeff_vector": list(row.coeff_vector),
                "occurrences": [
                    {
                        "cut": occ.cut,
                        "block_id": occ.block_id,
                        "multiplicity": occ.multiplicity,
                    }
                    for occ in row.occurrences
                ],
            }
        )
    return payload


__all__ = [
    "Occurrence",
    "RedundancyRow",
    "build_table",
    "build_table_from_logs",
    "canonical_linear",
    "serialize_table",
]
