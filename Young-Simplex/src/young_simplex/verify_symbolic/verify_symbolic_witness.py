"""Exact verification of a rational Young-sector witness.

This module is intentionally devoid of floating point arithmetic.  It promotes
a numerical hint into an exact rational witness, proves non-negativity on a
conservative separable region, and confirms negativity on at least one
PPT-consistent point supplied by the numerical explorer.  Any float encountered
in this pipeline raises an immediate error.
"""
from __future__ import annotations

import csv
from decimal import Decimal
from pathlib import Path
from typing import Dict, Iterable, List, Tuple

import sympy as sp

from young_simplex.verify_symbolic.rationalize_witness import (
    RationalWitness,
    rationalize_witness,
)

# Anchor relative paths to the repository root (two levels up from this file).
REPO_ROOT = Path(__file__).resolve().parents[2]
CANDIDATE_CSV = REPO_ROOT / "explore_numeric" / "results" / "candidate_points_numeric.csv"


# ---------------------------------------------------------------------------
# Safety guards
# ---------------------------------------------------------------------------


def _assert_no_float(obj) -> None:
    if isinstance(obj, float):
        raise ValueError("Float detected in symbolic verification stage")
    if isinstance(obj, dict):
        for val in obj.values():
            _assert_no_float(val)
        return
    try:
        for val in obj:  # type: ignore[operator]
            _assert_no_float(val)
    except TypeError:
        return


# ---------------------------------------------------------------------------
# Helpers for exact points and evaluations
# ---------------------------------------------------------------------------


_WEIGHT_KEYS: Tuple[str, ...] = ("w4", "w31", "w22", "w211")


def _parse_decimal_row(row: List[str]) -> Dict[str, sp.Rational]:
    weights: Dict[str, sp.Rational] = {}
    for key, entry in zip(_WEIGHT_KEYS, row):
        value = Decimal(entry)
        weights[key] = sp.Rational(value)
    _assert_no_float(weights)
    return weights


def _load_candidate_points(path: Path = CANDIDATE_CSV) -> List[Dict[str, sp.Rational]]:
    if not path.exists():
        raise FileNotFoundError(f"Candidate points missing at {path}")
    points: List[Dict[str, sp.Rational]] = []
    with path.open("r", encoding="utf-8") as fh:
        reader = csv.reader(fh)
        header = next(reader, None)
        for row in reader:
            if not row:
                continue
            points.append(_parse_decimal_row(row))
    if not points:
        raise ValueError("No candidate points supplied for verification")
    return points


def _witness_value(witness: RationalWitness, weights: Dict[str, sp.Rational]) -> sp.Rational:
    _assert_no_float(weights)
    coeffs = witness.coefficients
    value = sp.Integer(0)
    for key in _WEIGHT_KEYS:
        if key not in coeffs:
            raise KeyError(f"Witness missing coefficient for {key}")
        value += coeffs[key] * weights[key]
    return sp.Rational(value)


# ---------------------------------------------------------------------------
# Separable guard region
# ---------------------------------------------------------------------------


def _separable_vertices() -> List[Dict[str, sp.Rational]]:
    """Return vertices of a conservative separable simplex.

    The region ``w4 >= 1/2``, ``w31 >= 0``, ``w22 >= 0``, ``w211 >= 0``, and
    ``w4 + w31 + w22 + w211 = 1`` is a strict subset of the Young simplex and is
    reachable by symmetric product states dominated by the fully symmetric
    sector.  Since the witness is linear, non-negativity on the vertices implies
    non-negativity on the entire region.
    """

    half = sp.Rational(1, 2)
    zero = sp.Integer(0)
    vertices = [
        {"w4": sp.Integer(1), "w31": zero, "w22": zero, "w211": zero},
        {"w4": half, "w31": half, "w22": zero, "w211": zero},
        {"w4": half, "w31": zero, "w22": half, "w211": zero},
        {"w4": half, "w31": zero, "w22": zero, "w211": half},
    ]
    for vertex in vertices:
        _assert_no_float(vertex)
    return vertices


def _check_separable_nonnegativity(witness: RationalWitness) -> None:
    for vertex in _separable_vertices():
        value = _witness_value(witness, vertex)
        if value < 0:
            raise ValueError(f"Witness fails separable non-negativity at {vertex} with value {value}")


# ---------------------------------------------------------------------------
# Verification entry point
# ---------------------------------------------------------------------------


def verify() -> Tuple[RationalWitness, Dict[str, sp.Rational]]:
    witness = rationalize_witness()
    _check_separable_nonnegativity(witness)

    candidates = _load_candidate_points()
    for candidate in candidates:
        value = _witness_value(witness, candidate)
        if value < 0:
            print("SUCCESS: located PPT point with negative witness value")
            print("Witness coefficients (rational):", witness.coefficients)
            print("Violating point (rational):", candidate)
            print("Witness evaluation:", value)
            return witness, candidate
    raise ValueError("No candidate point produced a negative witness value")


def main() -> None:
    verify()


if __name__ == "__main__":
    main()
