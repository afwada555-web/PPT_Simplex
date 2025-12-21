"""State preparation utilities for three-party systems."""
from __future__ import annotations

import itertools
import random
from typing import Callable, Tuple

from young_simplex.youngsym.linalg import (
    Matrix,
    Vector,
    kron_vectors,
    normalize,
    outer,
    random_complex_vector,
)


def set_random_seed(seed: int | None) -> None:
    if seed is not None:
        random.seed(seed)


def random_pure_state(dim: int) -> Vector:
    vec = random_complex_vector(dim)
    return normalize(vec)


def density_from_state(state: Vector) -> Matrix:
    return outer(state, state)


def random_separable_state(d: int) -> Matrix:
    parts = [random_pure_state(d) for _ in range(3)]
    joint = kron_vectors(kron_vectors(parts[0], parts[1]), parts[2])
    return density_from_state(joint)


def random_biseparable_state(d: int, partition: Tuple[int, int] | None = None) -> Matrix:
    if partition is None:
        partition = (0, 1)
    if set(partition) not in ({0, 1}, {1, 2}, {0, 2}):
        raise ValueError("Partition must be a pair among (0,1), (1,2), (0,2)")

    other = ({0, 1, 2} - set(partition)).pop()
    ordering = list(partition) + [other]

    pair_state = random_pure_state(d * d)
    single_state = random_pure_state(d)
    combined = kron_vectors(pair_state, single_state)
    permuted = reorder_state(combined, ordering, d)
    return density_from_state(permuted)


def reorder_state(state: Vector, ordering: list[int], d: int) -> Vector:
    result = [0.0j for _ in range(d**3)]
    for i, j, k in itertools.product(range(d), repeat=3):
        src = [i, j, k]
        idx_ordered = src[ordering[0]] * d * d + src[ordering[1]] * d + src[ordering[2]]
        dest_index = i * d * d + j * d + k
        result[dest_index] = state[idx_ordered]
    return result


def ghz_state(d: int) -> Vector:
    vec = [0.0j for _ in range(d**3)]
    for i in range(d):
        index = i * d * d + i * d + i
        vec[index] = 1.0
    return normalize(vec)


def w_state(d: int) -> Vector:
    vec = [0.0j for _ in range(d**3)]
    basis = [(0, 0, 1), (0, 1, 0), (1, 0, 0)]
    for i, j, k in basis:
        idx = i * d * d + j * d + k
        vec[idx] = 1.0
    return normalize(vec)


def antisymmetric_state(d: int) -> Vector:
    if d < 3:
        raise ValueError("Fully antisymmetric state requires d>=3")
    vec = [0.0j for _ in range(d**3)]
    for perm in itertools.permutations([0, 1, 2]):
        sign = permutation_signature(perm)
        idx = perm[0] * d * d + perm[1] * d + perm[2]
        vec[idx] = sign
    return normalize(vec)


def permutation_signature(permutation: Tuple[int, int, int]) -> int:
    inversions = 0
    perm = list(permutation)
    for i in range(3):
        for j in range(i + 1, 3):
            if perm[i] > perm[j]:
                inversions += 1
    return -1 if inversions % 2 else 1


def add_depolarizing_noise(rho: Matrix, epsilon: float, d: int) -> Matrix:
    dim = d**3
    identity = [[0.0j for _ in range(dim)] for _ in range(dim)]
    for i in range(dim):
        identity[i][i] = 1.0 / dim
    noisy = [[(1 - epsilon) * rho[i][j] + epsilon * identity[i][j] for j in range(dim)] for i in range(dim)]
    return noisy


def random_generic_state(d: int) -> Matrix:
    vec = random_pure_state(d**3)
    return density_from_state(vec)


def sample_state_family(
    family: str, d: int, seed: int | None = None
) -> Callable[[], Matrix]:
    set_random_seed(seed)
    if family == "separable":
        return lambda: random_separable_state(d)
    if family == "biseparable":
        partitions = [(0, 1), (1, 2), (0, 2)]
        index = 0

        def sampler() -> Matrix:
            nonlocal index
            state = random_biseparable_state(d, partition=partitions[index % 3])
            index += 1
            return state

        return sampler
    if family == "ghz":
        ghz = density_from_state(ghz_state(d))
        return lambda: ghz
    if family == "w":
        w = density_from_state(w_state(d))
        return lambda: w
    if family == "antisymmetric":
        anti = density_from_state(antisymmetric_state(d))
        return lambda: anti
    if family == "random_pure":
        return lambda: random_generic_state(d)
    raise ValueError(f"Unknown family {family}")


