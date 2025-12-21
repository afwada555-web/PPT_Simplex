"""Symmetry operators and Young diagram projectors for three-party systems."""
from __future__ import annotations

import itertools
from functools import lru_cache
from typing import Dict, Iterable, Tuple

try:  # Optional dependency
    import numpy as np
except Exception:  # pragma: no cover - dependency optional at runtime
    np = None

from young_simplex.youngsym.linalg import (
    Matrix,
    allclose,
    dagger,
    eye,
    mat_add,
    mat_scalar_mul,
    mat_sum,
    matmul,
    real_if_close,
    scalar_trace_product,
    zeros,
)


def permutation_operator(permutation: Tuple[int, int, int], d: int) -> Matrix:
    perm = tuple(permutation)
    if sorted(perm) != [0, 1, 2]:
        raise ValueError("Permutation must be a rearrangement of (0, 1, 2)")

    dim = d**3
    op = zeros(dim, dim)
    for i, j, k in itertools.product(range(d), repeat=3):
        src_index = i * d * d + j * d + k
        target = [i, j, k]
        permuted = [target[p] for p in perm]
        tgt_index = permuted[0] * d * d + permuted[1] * d + permuted[2]
        op[tgt_index][src_index] = 1.0
    return op


def swap_operator(i: int, j: int, d: int) -> Matrix:
    if i == j or not {i, j} <= {0, 1, 2}:
        raise ValueError("Swap indices must be distinct and between 0 and 2")
    perm = list(range(3))
    perm[i], perm[j] = perm[j], perm[i]
    return permutation_operator(tuple(perm), d)


def _all_permutations() -> Iterable[Tuple[int, int, int]]:
    return itertools.permutations([0, 1, 2])


def symmetric_projector(d: int) -> Matrix:
    projectors = [permutation_operator(pi, d) for pi in _all_permutations()]
    return mat_scalar_mul(mat_sum(projectors), 1 / 6.0)


def antisymmetric_projector(d: int) -> Matrix:
    projectors = []
    for pi in _all_permutations():
        sign = permutation_signature(pi)
        projectors.append(mat_scalar_mul(permutation_operator(pi, d), sign))
    return mat_scalar_mul(mat_sum(projectors), 1 / 6.0)


def mixed_projector(d: int) -> Matrix:
    dim = d**3
    identity = eye(dim)
    sym = symmetric_projector(d)
    asym = antisymmetric_projector(d)
    combined = mat_add(sym, asym)
    neg_combined = mat_scalar_mul(combined, -1.0)
    return mat_add(identity, neg_combined)


def permutation_signature(permutation: Tuple[int, int, int]) -> int:
    inversions = 0
    perm = list(permutation)
    for i in range(3):
        for j in range(i + 1, 3):
            if perm[i] > perm[j]:
                inversions += 1
    return -1 if inversions % 2 else 1


def pair_projectors(d: int) -> Dict[Tuple[int, int], Tuple[Matrix, Matrix]]:
    pairs: Dict[Tuple[int, int], Tuple[Matrix, Matrix]] = {}
    dim = d**3
    identity = eye(dim)
    for i, j in [(0, 1), (1, 2), (0, 2)]:
        w_ij = swap_operator(i, j, d)
        sym = mat_scalar_mul(mat_add(identity, w_ij), 0.5)
        asym = mat_scalar_mul(mat_add(identity, mat_scalar_mul(w_ij, -1.0)), 0.5)
        pairs[(i, j)] = (sym, asym)
    return pairs


def young_sector_probabilities(rho: Matrix, d: int) -> Dict[str, float]:
    pi_sym = symmetric_projector(d)
    pi_asym = antisymmetric_projector(d)
    pi_mix = mixed_projector(d)
    return {
        "p_sym": float(real_if_close(scalar_trace_product(pi_sym, rho))),
        "p_mix": float(real_if_close(scalar_trace_product(pi_mix, rho))),
        "p_asym": float(real_if_close(scalar_trace_product(pi_asym, rho))),
    }


def pairwise_asymmetry_probabilities(rho: Matrix, d: int) -> Dict[str, float]:
    probabilities: Dict[str, float] = {}
    label_map = {(0, 1): "p_asym_12", (1, 2): "p_asym_23", (0, 2): "p_asym_31"}
    for (i, j), (_sym, asym) in pair_projectors(d).items():
        key = label_map[(i, j)]
        probabilities[key] = float(real_if_close(scalar_trace_product(asym, rho)))
    return probabilities


@lru_cache(maxsize=None)
def young_projectors_numpy(d: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Return Young projectors as NumPy arrays for three-party systems.

    The projectors are cached per local dimension to avoid recomputation.
    """

    if np is None:
        raise ImportError("NumPy is required for NumPy projector access")

    pi_sym = np.asarray(symmetric_projector(d), dtype=complex)
    pi_mix = np.asarray(mixed_projector(d), dtype=complex)
    pi_asym = np.asarray(antisymmetric_projector(d), dtype=complex)
    return pi_sym, pi_mix, pi_asym


