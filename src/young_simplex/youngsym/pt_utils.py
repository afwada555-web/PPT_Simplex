"""Utilities for partial transposition of tensor operators."""
from __future__ import annotations

import numpy as np
from numpy.typing import ArrayLike


def partial_transpose(A: ArrayLike, d: int, n: int, subsys) -> np.ndarray:
    """Return the partial transpose of ``A`` over the specified subsystems.

    Parameters
    ----------
    A:
        Square matrix representing an operator on ``(\\mathbb{C}^d)^{\\otimes n}``.
    d:
        Local dimension of each subsystem.
    n:
        Number of subsystems (so ``A`` has shape ``(d**n, d**n)``).
    subsys:
        Iterable of subsystem indices in ``[0, n-1]`` to transpose. A single
        integer is also accepted.

    Notes
    -----
    The implementation reshapes ``A`` into a ``2n``-index tensor, swaps the row
    and column index for each subsystem listed in ``subsys``, and reshapes back
    to matrix form.  The operation is deterministic and does not mutate the
    input array.
    """

    arr = np.asarray(A)
    if arr.shape != (d**n, d**n):
        raise ValueError(f"Expected shape {(d**n, d**n)}, got {arr.shape}")

    subsystems = {subsys} if isinstance(subsys, int) else set(subsys)
    if not subsystems.issubset(set(range(n))):
        raise ValueError(f"subsys must be indices in [0, {n-1}]")

    tensor = arr.reshape((d,) * (2 * n))
    perm = list(range(2 * n))
    for k in subsystems:
        perm[k], perm[n + k] = perm[n + k], perm[k]
    transposed = tensor.transpose(perm)
    return transposed.reshape(arr.shape)


if __name__ == "__main__":
    rng = np.random.default_rng(0)
    d = 2
    n = 3
    A = rng.standard_normal((d ** n, d ** n))
    for subsys in (0, 1, 2, [0, 2], []):
        pt = partial_transpose(A, d=d, n=n, subsys=subsys)
        back = partial_transpose(pt, d=d, n=n, subsys=subsys)
        assert np.allclose(A, back)
    print("pt_utils self-tests passed")
