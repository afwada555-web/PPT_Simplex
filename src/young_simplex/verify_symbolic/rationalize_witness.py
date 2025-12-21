"""Rational promotion of numerical witness hints.

This module forms the bridge between the numerical exploration layer and the
exact symbolic verifier.  It consumes the floating-point coefficients emitted by
``explore_numeric/find_witness_numeric.py`` and attempts to promote each entry to
an exact :class:`sympy.Rational` via ``sympy.nsimplify`` using a tiny algebraic
basis.  Any appearance of ``float`` objects triggers an immediate error to guard
against accidental numeric leakage into the symbolic stage.
"""
from __future__ import annotations

import json
from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path
from typing import Dict

import sympy as sp

# The symbolic layer consumes artifacts written at the repository root.  Hop two
# levels up to anchor relative paths to the top-level project directory.
REPO_ROOT = Path(__file__).resolve().parents[2]
HINT_PATH = REPO_ROOT / "explore_numeric" / "hints" / "witness_hint.json"


@dataclass
class RationalWitness:
    coefficients: Dict[str, sp.Rational]

    def linear_form(self):
        return self.coefficients


def _assert_no_float(obj) -> None:
    if isinstance(obj, float):
        raise ValueError("Float detected in symbolic rationalization stage")
    if isinstance(obj, dict):
        for val in obj.values():
            _assert_no_float(val)
        return
    try:
        for val in obj:  # type: ignore[operator]
            _assert_no_float(val)
    except TypeError:
        return


def _load_hint(path: Path = HINT_PATH) -> Dict[str, Decimal]:
    if not path.exists():
        raise FileNotFoundError(f"Witness hint not found at {path}")
    with path.open("r", encoding="utf-8") as fh:
        raw = json.load(fh, parse_float=Decimal)
    _assert_no_float(raw)
    coeffs = raw.get("coefficients")
    if coeffs is None:
        raise ValueError("Witness hint missing 'coefficients' entry")
    _assert_no_float(coeffs)
    return {key: Decimal(val) for key, val in coeffs.items()}


def rationalize_witness(path: Path = HINT_PATH) -> RationalWitness:
    """Return a rationalized witness from the stored numerical hint."""

    raw_coeffs = _load_hint(path)
    rational_coeffs: Dict[str, sp.Rational] = {}
    basis = [1, sp.sqrt(2), sp.sqrt(3)]
    for key, value in raw_coeffs.items():
        candidate = sp.nsimplify(value, rational=True, tol=1e-10, maxsteps=50, basis=basis)
        if candidate.is_Rational:
            rational_coeffs[key] = sp.Rational(candidate)
            continue
        if candidate.is_number:
            # Catch algebraic numbers that can be turned into rationals
            candidate = sp.nsimplify(candidate, rational=True)
        if not candidate.is_Rational:
            raise ValueError(f"Failed to rationalize coefficient {key}: {value}")
        rational_coeffs[key] = sp.Rational(candidate)
    return RationalWitness(rational_coeffs)


def main() -> None:
    witness = rationalize_witness()
    print("Rationalized witness coefficients:")
    for key, value in witness.coefficients.items():
        print(f"  {key}: {value}")


if __name__ == "__main__":
    main()
