"""Exact partial transpose utilities using SymPy matrices."""
from __future__ import annotations

import sympy as sp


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


def partial_transpose_exact(rho: sp.Matrix, d: int, n: int, subsys: tuple[int, ...]) -> sp.Matrix:
    """Return the partial transpose of ``rho`` over ``subsys`` exactly."""

    subsystems = set(subsys)
    if not subsystems.issubset(set(range(n))):
        raise ValueError(f"subsys must be indices in [0, {n - 1}]")

    dim = d ** n
    if rho.shape != (dim, dim):
        raise ValueError(f"Expected shape {(dim, dim)}, got {rho.shape}")

    result = sp.MutableSparseMatrix(dim, dim, {})
    for row in range(dim):
        row_digits = _digits_base(row, d, n)
        for col in range(dim):
            col_digits = _digits_base(col, d, n)
            new_row_digits = list(row_digits)
            new_col_digits = list(col_digits)
            for k in subsystems:
                new_row_digits[k], new_col_digits[k] = col_digits[k], row_digits[k]
            new_row = _index_from_digits(tuple(new_row_digits), d)
            new_col = _index_from_digits(tuple(new_col_digits), d)
            result[new_row, new_col] = rho[row, col]

    return sp.SparseMatrix(result)


__all__ = ["partial_transpose_exact"]
