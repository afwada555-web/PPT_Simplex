"""Partial transpose of exact S4 Omegas for common bipartitions."""
from __future__ import annotations

from typing import Dict

import sympy as sp

from young_simplex.youngsym.pt_utils_exact import partial_transpose_exact
from young_simplex.youngsym.young_projectors_exact import build_omegas_exact


CUTS = {
    "12_34": (0, 1),
    "1_234": (0,),
}


def build_pt_omegas_exact(cut: str, d: int = 3) -> Dict[str, sp.Matrix]:
    """Return partially transposed exact ``Ω_λ`` for a specified bipartition."""

    if cut not in CUTS:
        raise ValueError(f"unknown cut {cut!r}")

    omegas = build_omegas_exact(d=d)
    subsys = CUTS[cut]
    return {
        label: partial_transpose_exact(omega, d=d, n=4, subsys=subsys)
        for label, omega in omegas.items()
    }


__all__ = ["build_pt_omegas_exact", "CUTS"]
