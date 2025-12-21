"""Partial transpose of S4 Omegas for common bipartitions."""
from __future__ import annotations

from typing import Dict

import numpy as np

from young_simplex.youngsym.pt_utils import partial_transpose
from young_simplex.youngsym.young_projectors import build_omegas


CUTS = {
    "12_34": (0, 1),
    "1_234": (0,),
}


def build_pt_omegas(cut: str, d: int = 3) -> Dict[str, np.ndarray]:
    """Return partially transposed ``Ω_λ`` for a specified bipartition.

    Parameters
    ----------
    cut:
        One of ``"12_34"`` (first two parties vs last two) or ``"1_234"``
        (first vs remaining three).
    d:
        Local dimension.
    """

    if cut not in CUTS:
        raise ValueError(f"unknown cut {cut!r}")

    omegas = build_omegas(d=d)
    subsys = CUTS[cut]
    pt_omegas: Dict[str, np.ndarray] = {}
    for label, omega in omegas.items():
        pt_omegas[label] = partial_transpose(omega, d=d, n=4, subsys=subsys)
    return pt_omegas


if __name__ == "__main__":
    for name in CUTS:
        res = build_pt_omegas(name, d=3)
        traces = {k: float(np.trace(v).real) for k, v in res.items()}
        print(name, traces)
