"""Character data for irreducible representations of :math:`S_4`.

The values are hard-coded to avoid any heavy symbolic dependencies while still
providing quick access to character-theoretic quantities.  Cycle types are
encoded as tuples of positive integers sorted in non-increasing order, e.g.
``(2, 1, 1)``.
"""
from __future__ import annotations

from typing import Dict, Tuple

# Conjugacy class sizes for S4 indexed by cycle type
CLASS_SIZES: Dict[Tuple[int, ...], int] = {
    (1, 1, 1, 1): 1,
    (2, 1, 1): 6,
    (2, 2): 3,
    (3, 1): 8,
    (4,): 6,
}


# Characters indexed by irrep label then cycle type
_CHARACTERS: Dict[str, Dict[Tuple[int, ...], int]] = {
    "4": {
        (1, 1, 1, 1): 1,
        (2, 1, 1): 1,
        (2, 2): 1,
        (3, 1): 1,
        (4,): 1,
    },
    "31": {
        (1, 1, 1, 1): 3,
        (2, 1, 1): 1,
        (2, 2): -1,
        (3, 1): 0,
        (4,): -1,
    },
    "22": {
        (1, 1, 1, 1): 2,
        (2, 1, 1): 0,
        (2, 2): 2,
        (3, 1): -1,
        (4,): 0,
    },
    "211": {
        (1, 1, 1, 1): 3,
        (2, 1, 1): -1,
        (2, 2): -1,
        (3, 1): 0,
        (4,): 1,
    },
    # Optional sign representation for completeness
    "1111": {
        (1, 1, 1, 1): 1,
        (2, 1, 1): -1,
        (2, 2): 1,
        (3, 1): 1,
        (4,): -1,
    },
}


def d_lambda(label: str) -> int:
    """Return the dimension of the irreducible representation ``label``."""

    try:
        return _CHARACTERS[label][(1, 1, 1, 1)]
    except KeyError as exc:  # pragma: no cover - defensive
        raise ValueError(f"Unknown irrep label: {label}") from exc


def chi(label: str, cycle: Tuple[int, ...]) -> int:
    """Return the character value :math:`\\chi^{label}(cycle)`."""

    try:
        return _CHARACTERS[label][cycle]
    except KeyError as exc:  # pragma: no cover - defensive
        raise ValueError(f"Unknown label or cycle type: {label}, {cycle}") from exc


if __name__ == "__main__":
    # Dimension sanity checks
    assert d_lambda("4") == 1
    assert d_lambda("31") == 3
    assert d_lambda("22") == 2
    assert d_lambda("211") == 3

    # Row orthogonality: sum_{g} chi_lambda(g) chi_mu(g) = |G| delta_{lambda mu}
    labels = ["4", "31", "22", "211", "1111"]
    order = 24
    for a in labels:
        for b in labels:
            inner = sum(
                CLASS_SIZES[cycle] * chi(a, cycle) * chi(b, cycle)
                for cycle in CLASS_SIZES
            )
            if a == b:
                assert inner == order, (a, b, inner)
            else:
                assert inner == 0, (a, b, inner)

    # Column orthogonality using class sizes
    for cycle1 in CLASS_SIZES:
        for cycle2 in CLASS_SIZES:
            inner = sum(
                chi(label, cycle1) * chi(label, cycle2)
                for label in labels
            )
            if cycle1 == cycle2:
                assert inner == order / CLASS_SIZES[cycle1], (cycle1, cycle2, inner)
            else:
                assert inner == 0, (cycle1, cycle2, inner)

    print("s4_characters self-tests passed")
