"""S4 Young projectors and normalized isotypic states on four qudits.

The module constructs the permutation representation of :math:`S_4` on
:math:`(\mathbb{C}^d)^{\otimes 4}` and the corresponding central
projectors obtained from irreducible characters.  Only the projectors that
have non-zero rank for a given local dimension are returned by default.
"""

from __future__ import annotations

import itertools
from typing import Dict, List, Tuple

import numpy as np


Permutation = Tuple[int, int, int, int]


def permutation_operator(perm: Permutation, d: int) -> np.ndarray:
    """Matrix of the permutation operator ``V_perm`` on four parties."""

    dim = d ** 4
    mat = np.zeros((dim, dim), dtype=complex)
    for idx in range(dim):
        work = idx
        digits: List[int] = [0, 0, 0, 0]
        for pos in range(3, -1, -1):
            digits[pos] = work % d
            work //= d
        permuted = [digits[i] for i in perm]
        mapped = 0
        for val in permuted:
            mapped = mapped * d + val
        mat[mapped, idx] = 1.0
    return mat


def all_s4_permutations() -> List[Permutation]:
    return [tuple(p) for p in itertools.permutations(range(4))]


def _cycle_type(perm: Permutation) -> Tuple[int, ...]:
    """Return the cycle type of a permutation as a sorted tuple."""

    seen = [False] * 4
    cycles: List[int] = []
    for i in range(4):
        if seen[i]:
            continue
        length = 0
        j = i
        while not seen[j]:
            seen[j] = True
            j = perm[j]
            length += 1
        cycles.append(length)
    cycles.sort(reverse=True)
    return tuple(cycles)


# Character values for S4 indexed by conjugacy class.
CHAR_TABLE: Dict[str, Dict[Tuple[int, ...], int]] = {
    "4": {
        (4,): 1,
        (3, 1): 1,
        (2, 2): 1,
        (2, 1, 1): 1,
        (1, 1, 1, 1): 1,
    },
    "31": {
        (4,): -1,
        (3, 1): 0,
        (2, 2): -1,
        (2, 1, 1): 1,
        (1, 1, 1, 1): 3,
    },
    "22": {
        (4,): 0,
        (3, 1): -1,
        (2, 2): 2,
        (2, 1, 1): 0,
        (1, 1, 1, 1): 2,
    },
    "211": {
        (4,): 1,
        (3, 1): 0,
        (2, 2): -1,
        (2, 1, 1): -1,
        (1, 1, 1, 1): 3,
    },
    "1111": {
        (4,): -1,
        (3, 1): 1,
        (2, 2): 1,
        (2, 1, 1): -1,
        (1, 1, 1, 1): 1,
    },
}

# Dimensions of the corresponding irreps.
IRREP_DIMS = {"4": 1, "31": 3, "22": 2, "211": 3, "1111": 1}


def build_projectors(d: int) -> Dict[str, np.ndarray]:
    """Construct all Young projectors for ``S4``.

    Returns
    -------
    dict
        Keys are partition labels ``"4"``, ``"31"``, ``"22"``, ``"211"``,
        and ``"1111"``.  The values are ``(d**4, d**4)`` matrices.
    """

    perms = all_s4_permutations()
    perm_ops = {p: permutation_operator(p, d) for p in perms}
    projectors: Dict[str, np.ndarray] = {}
    for label, chars in CHAR_TABLE.items():
        coeff = IRREP_DIMS[label] / 24.0
        acc = np.zeros((d ** 4, d ** 4), dtype=complex)
        for perm in perms:
            chi = chars[_cycle_type(perm)]
            acc += chi * perm_ops[perm]
        projectors[label] = coeff * acc
    return projectors


def get_omegas_s4(d: int = 3) -> Dict[str, np.ndarray]:
    """Return normalized projectors ``Ω_λ`` for the non-zero S4 sectors.

    The normalization is ``Ω_λ = P_λ / tr(P_λ)``.  The antisymmetric sector
    ``[1^4]`` has zero rank for ``d=3`` and is therefore omitted.
    """

    projectors = build_projectors(d)
    omegas: Dict[str, np.ndarray] = {}
    for label in ("4", "31", "22", "211"):
        proj = projectors[label]
        tr = np.trace(proj).real
        if abs(tr) < 1e-12:
            raise ValueError(f"Projector {label} has zero trace; cannot normalize")
        omegas[label] = proj / tr
    return omegas


def projector_traces(d: int = 3) -> Dict[str, float]:
    """Return traces of all Young projectors for reference."""

    projectors = build_projectors(d)
    return {label: float(np.trace(mat).real) for label, mat in projectors.items()}


__all__ = [
    "Permutation",
    "permutation_operator",
    "all_s4_permutations",
    "build_projectors",
    "get_omegas_s4",
    "projector_traces",
]
