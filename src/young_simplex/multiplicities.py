"""Multiplicity utilities for Young projectors.

All computations are performed with exact SymPy rationals to avoid
floating-point errors.  Multiplicities are computed via the hook-length
formula for :math:`S_n` and the hook-content formula for :math:`U(d)`.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable, Tuple

import sympy as sp

Partition = Tuple[int, ...]


@dataclass(frozen=True)
class MultiplicityRecord:
    """Container for multiplicity data of a partition."""

    partition: Partition
    symmetric_dim: sp.Rational
    unitary_dim: sp.Rational
    multiplicity: sp.Rational


def _cells(partition: Partition) -> Iterable[tuple[int, int]]:
    for i, row_len in enumerate(partition, start=1):
        for j in range(1, row_len + 1):
            yield i, j


def _hook_length(partition: Partition, i: int, j: int) -> int:
    row_len = partition[i - 1]
    below = sum(1 for row in partition[i:] if row >= j)
    right = row_len - j
    return right + below + 1


def _symmetric_group_dimension(partition: Partition) -> sp.Rational:
    n = sum(partition)
    hooks = sp.prod(_hook_length(partition, i, j) for i, j in _cells(partition))
    return sp.factorial(n) / hooks


def _unitary_irrep_dimension(partition: Partition, d: int) -> sp.Rational:
    factors = []
    for i, j in _cells(partition):
        factors.append(sp.Rational(d + j - i, _hook_length(partition, i, j)))
    return sp.prod(factors)


def multiplicity(partition: Partition, d: int) -> MultiplicityRecord:
    sym_dim = _symmetric_group_dimension(partition)
    u_dim = _unitary_irrep_dimension(partition, d)
    return MultiplicityRecord(
        partition=partition,
        symmetric_dim=sym_dim,
        unitary_dim=u_dim,
        multiplicity=sym_dim * u_dim,
    )


def multiplicities_for(d: int, partitions: Iterable[Partition]) -> dict[Partition, MultiplicityRecord]:
    return {tuple(part): multiplicity(tuple(part), d) for part in partitions}


def multiplicities_for_n(d: int, n: int) -> dict[Partition, MultiplicityRecord]:
    """Return multiplicities for all partitions of ``n``."""

    partitions: list[Partition] = []

    def _gen(prefix: tuple[int, ...], remaining: int) -> None:
        if remaining == 0:
            partitions.append(prefix)
            return
        max_next = prefix[-1] if prefix else remaining
        for val in range(max_next, 0, -1):
            _gen(prefix + (val,), remaining - val)

    _gen((), n)
    return multiplicities_for(d, partitions)


__all__ = [
    "MultiplicityRecord",
    "Partition",
    "multiplicities_for",
    "multiplicities_for_n",
    "multiplicity",
]
