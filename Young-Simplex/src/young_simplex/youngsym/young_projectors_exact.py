"""Exact Young projectors and Omegas for four-party systems."""
from __future__ import annotations

from typing import Dict

import sympy as sp

from young_simplex.youngsym.permrep_exact import build_perm_rep_exact
from young_simplex.youngsym.s4_characters import chi, d_lambda
from young_simplex.youngsym.s4_utils import cycle_type, enumerate_s4

Label = str


def build_projectors_exact(d: int = 3) -> Dict[Label, sp.Matrix]:
    """Construct Young projectors ``P_λ`` with exact rational coefficients."""

    perms = list(enumerate_s4())
    rep = build_perm_rep_exact(d=d, n=4)
    projectors: Dict[Label, sp.Matrix] = {}

    for label in ("4", "31", "22", "211"):
        coeff = sp.Rational(d_lambda(label), 24)
        acc = sp.zeros(d ** 4)
        for p in perms:
            acc += chi(label, cycle_type(p)) * rep[p]
        projectors[label] = coeff * acc

    return projectors


def build_omegas_exact(d: int = 3) -> Dict[Label, sp.Matrix]:
    """Return normalized projectors ``Ω_λ = P_λ / tr(P_λ)`` exactly."""

    projectors = build_projectors_exact(d=d)
    omegas: Dict[Label, sp.Matrix] = {}
    for label, proj in projectors.items():
        tr_val = sp.trace(proj)
        if tr_val == 0:
            raise ValueError(f"Zero trace encountered for {label}")
        omegas[label] = proj / tr_val
    return omegas


__all__ = ["build_projectors_exact", "build_omegas_exact"]
