"""Utility helpers for working with the symmetric group :math:`S_4`.

The module exposes a deterministic enumeration of all permutations of
``{0,1,2,3}`` represented as tuples and basic group operations.  No external
dependencies beyond the Python standard library are required.
"""
from __future__ import annotations

from itertools import permutations
from typing import List, Sequence, Tuple

Permutation = Tuple[int, int, int, int]


def enumerate_s4() -> List[Permutation]:
    """Return all permutations of ``{0,1,2,3}`` in lexicographic order.

    The deterministic order is the natural tuple ordering produced by
    :func:`itertools.permutations` on the sorted input ``[0, 1, 2, 3]``.
    """

    return list(permutations((0, 1, 2, 3)))


def compose(p: Sequence[int], q: Sequence[int]) -> Permutation:
    """Return the composition ``p ∘ q`` of two permutations.

    The composition follows the convention ``(p ∘ q)[i] = p[q[i]]`` meaning that
    ``q`` acts first and ``p`` acts second.  The result is returned as a
    four-tuple.
    """

    return tuple(p[q[i]] for i in range(4))  # type: ignore[return-value]


def invert(p: Sequence[int]) -> Permutation:
    """Return the inverse permutation of ``p`` as a tuple."""

    inv = [0] * 4
    for i, pi in enumerate(p):
        inv[pi] = i
    return tuple(inv)  # type: ignore[return-value]


def cycle_type(p: Sequence[int]) -> Tuple[int, ...]:
    """Return the canonical cycle type of ``p`` as a tuple of lengths.

    The cycle type is a tuple of positive integers sorted in non-increasing
    order; fixed points appear as cycles of length ``1``.
    """

    visited = [False] * 4
    lengths: List[int] = []
    for start in range(4):
        if visited[start]:
            continue
        length = 0
        i = start
        while not visited[i]:
            visited[i] = True
            i = p[i]
            length += 1
        lengths.append(length)
    lengths.sort(reverse=True)
    return tuple(lengths)


if __name__ == "__main__":
    perms = enumerate_s4()
    assert len(perms) == 24
    assert len(set(perms)) == 24

    e = perms[0]
    assert e == (0, 1, 2, 3)
    assert compose(e, e) == e
    assert invert(e) == e

    for p in perms:
        inv = invert(p)
        assert compose(p, inv) == e
        assert compose(inv, p) == e

    # Basic cycle type checks
    assert cycle_type((0, 1, 2, 3)) == (1, 1, 1, 1)
    assert cycle_type((1, 0, 2, 3)) == (2, 1, 1)
    assert cycle_type((2, 0, 1, 3)) == (3, 1)
    assert cycle_type((1, 2, 3, 0)) == (4,)

    print("s4_utils self-tests passed")
