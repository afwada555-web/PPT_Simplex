"""Exact permutation representation matrices for tensor powers.

This module mirrors :mod:`youngsym.permrep` but constructs SymPy matrices
without introducing floating point numbers.  The basis ordering is
lexicographic with the most significant digit corresponding to the first
tensor factor.
"""
from __future__ import annotations

import sympy as sp

from young_simplex.youngsym.s4_utils import enumerate_s4


def _digits_base(value: int, base: int, length: int) -> tuple[int, ...]:
    digits = [0] * length
    tmp = value
    for idx in range(length - 1, -1, -1):
        digits[idx] = tmp % base
        tmp //= base
    return tuple(digits)


def _index_from_digits(digits: tuple[int, ...], base: int) -> int:
    idx = 0
    for digit in digits:
        idx = idx * base + digit
    return idx


def build_perm_rep_exact(d: int, n: int = 4) -> dict[tuple[int, int, int, int], sp.Matrix]:
    """Construct permutation representation matrices with exact entries.

    Parameters
    ----------
    d:
        Local dimension of each subsystem.
    n:
        Number of subsystems.  Only ``n=4`` is supported to match
        :func:`youngsym.s4_utils.enumerate_s4`.
    """

    if n != 4:
        raise ValueError("build_perm_rep_exact is specialized for n=4")

    dim = d ** n
    rep: dict[tuple[int, int, int, int], sp.Matrix] = {}

    for p in enumerate_s4():
        inv_p = [0] * n
        for idx, val in enumerate(p):
            inv_p[val] = idx

        mat = sp.MutableSparseMatrix(dim, dim, {})
        for col in range(dim):
            digits = _digits_base(col, d, n)
            permuted = tuple(digits[inv_p[i]] for i in range(n))
            row = _index_from_digits(permuted, d)
            mat[row, col] = 1

        rep[tuple(p)] = sp.SparseMatrix(mat)

    return rep


__all__ = ["build_perm_rep_exact"]
