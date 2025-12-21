"""Permutation representation matrices for tensor powers."""
from __future__ import annotations

import numpy as np
from itertools import permutations as it_permutations

from young_simplex.youngsym.s4_utils import compose, enumerate_s4, invert


def _digits_base(value: int, base: int, length: int) -> tuple[int, ...]:
    """Return the base-``base`` digits of ``value`` padded to ``length``."""

    return np.unravel_index(value, (base,) * length)


def _index_from_digits(digits: tuple[int, ...], base: int) -> int:
    return int(np.ravel_multi_index(digits, (base,) * len(digits)))


def build_perm_rep(d: int = 3, n: int = 4) -> dict[tuple[int, ...], np.ndarray]:
    """Construct permutation representation matrices for :math:`S_n` on ``(C^d)^⊗n``.

    The basis ordering is lexicographic with the most significant digit
    corresponding to the first tensor factor.  The action of a permutation ``p``
    on a basis vector ``|i_0, \\ldots, i_{n-1}>`` is defined by

    ``V[p] |i_0, ..., i_{n-1}> = |i_{p^{-1}(0)}, ..., i_{p^{-1}(n-1)}>.``

    Parameters
    ----------
    d:
        Local dimension of each subsystem.
    n:
        Number of subsystems.  The default ``n=4`` matches :func:`enumerate_s4`.

    Returns
    -------
    dict
        Mapping permutations (as tuples) to square numpy arrays of shape
        ``(d**n, d**n)``.
    """

    permutations = enumerate_s4() if n == 4 else list(it_permutations(range(n)))
    dim = d ** n
    rep: dict[tuple[int, ...], np.ndarray] = {}

    for p in permutations:
        if len(p) == 4:
            inv_p = invert(p)
        else:
            inv_p_list = [0] * n
            for idx, val in enumerate(p):
                inv_p_list[val] = idx
            inv_p = tuple(inv_p_list)
        mat = np.zeros((dim, dim))
        for col in range(dim):
            digits = _digits_base(col, d, n)
            permuted = tuple(digits[inv_p[i]] for i in range(n))
            row = _index_from_digits(permuted, d)
            mat[row, col] = 1.0
        rep[tuple(p)] = mat
    return rep


if __name__ == "__main__":
    d = 2
    n = 4
    rep = build_perm_rep(d=d, n=n)
    identity = (0, 1, 2, 3)
    dim = d ** n
    assert np.allclose(rep[identity], np.eye(dim))

    perms = list(rep.keys())[:5]
    for p in perms:
        for q in perms:
            composed = compose(p, q)
            assert np.allclose(rep[p] @ rep[q], rep[composed])

    print("permrep self-tests passed")
