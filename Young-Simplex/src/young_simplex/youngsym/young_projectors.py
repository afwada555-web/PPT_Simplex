"""Young projectors and normalized Omegas for four-party systems.

This module relies on the deterministic S4 helpers from :mod:`youngsym.s4_utils`
 and :mod:`youngsym.s4_characters` together with the permutation
representation matrices from :mod:`youngsym.permrep`.
"""
from __future__ import annotations

from typing import Dict, Iterable, Tuple

import numpy as np

from young_simplex.youngsym.permrep import build_perm_rep
from young_simplex.youngsym.s4_characters import chi, d_lambda
from young_simplex.youngsym.s4_utils import cycle_type, enumerate_s4

Label = str
Permutation = Tuple[int, int, int, int]


def build_projectors(d: int = 3) -> Dict[Label, np.ndarray]:
    """Construct the S4 Young projectors for ``(C^d)^⊗4``.

    Parameters
    ----------
    d:
        Local dimension for each subsystem.

    Returns
    -------
    dict
        Mapping from partition labels to projectors ``P_λ``.
    """

    perms: Iterable[Permutation] = enumerate_s4()
    rep = build_perm_rep(d=d, n=4)
    projectors: Dict[Label, np.ndarray] = {}

    for label in ("4", "31", "22", "211"):
        coeff = d_lambda(label) / 24.0
        acc = np.zeros_like(next(iter(rep.values())))
        for p in perms:
            acc = acc + chi(label, cycle_type(p)) * rep[p]
        projectors[label] = coeff * acc
    return projectors


def build_omegas(d: int = 3) -> Dict[Label, np.ndarray]:
    """Return normalized projectors ``Ω_λ = P_λ / tr(P_λ)``."""

    projectors = build_projectors(d=d)
    omegas: Dict[Label, np.ndarray] = {}
    for label, proj in projectors.items():
        tr = float(np.trace(proj).real)
        if abs(tr) < 1e-12:
            raise ValueError(f"Zero trace encountered for {label}")
        omegas[label] = proj / tr
    return omegas


def _fro_norm(mat: np.ndarray) -> float:
    return float(np.linalg.norm(mat, ord="fro"))


def sanity_checks(d: int = 3) -> None:
    """Run basic projector sanity checks."""

    projectors = build_projectors(d=d)
    omegas = build_omegas(d=d)

    for label, proj in projectors.items():
        err = _fro_norm(proj @ proj - proj)
        print(f"idempotency error {label}: {err:.3e}")

    labels = list(projectors)
    for i, a in enumerate(labels):
        for b in labels[i + 1 :]:
            overlap = _fro_norm(projectors[a] @ projectors[b])
            print(f"overlap {a}-{b}: {overlap:.3e}")

    for label, proj in projectors.items():
        r = int(round(float(np.trace(proj).real)))
        print(f"rank estimate {label}: {r}")


if __name__ == "__main__":
    sanity_checks(d=3)
