"""Partial transpose utilities for four-party systems."""

from __future__ import annotations

import numpy as np


def partial_transpose(rho: np.ndarray, d: int, subs_to_transpose) -> np.ndarray:
    """Partial transpose over selected subsystems.

    Parameters
    ----------
    rho:
        Density matrix acting on ``(C^d)^{\otimes 4}``.
    d:
        Local dimension.
    subs_to_transpose:
        Iterable of subsystem indices in ``{0, 1, 2, 3}`` on which the
        transpose is applied.
    """

    subs_set = set(subs_to_transpose)
    tensor = rho.reshape([d] * 8)
    axes = list(range(8))
    for s in subs_set:
        axes[s], axes[4 + s] = axes[4 + s], axes[s]
    transposed = np.transpose(tensor, axes)
    return transposed.reshape(rho.shape)


def hermitize(a: np.ndarray) -> np.ndarray:
    """Return the Hermitian part of ``a``."""

    return 0.5 * (a + a.conj().T)


__all__ = ["partial_transpose", "hermitize"]
