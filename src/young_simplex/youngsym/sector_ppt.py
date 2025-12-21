"""Sector-wise PPT detection after Young decomposition for three parties."""
from __future__ import annotations

from functools import lru_cache
import random
from typing import Dict, Tuple

from young_simplex.youngsym.linalg import matmul, vec_norm, zeros
from young_simplex.youngsym.symmetry import (
    antisymmetric_projector,
    mixed_projector,
    permutation_operator,
    symmetric_projector,
)


@lru_cache(maxsize=None)
def _projectors(d: int):
    return {
        "sym": symmetric_projector(d),
        "mix": mixed_projector(d),
        "asym": antisymmetric_projector(d),
    }


def partial_transpose(rho, dims: Tuple[int, ...], sys: int):
    """Partial transpose ``rho`` over subsystem ``sys`` given subsystem ``dims``."""

    dim_total = 1
    for dim in dims:
        dim_total *= dim
    result = zeros(dim_total, dim_total)
    for r in range(dim_total):
        idx_r = _index_to_tuple(r, dims)
        for c in range(dim_total):
            idx_c = _index_to_tuple(c, dims)
            sr = list(idx_r)
            sc = list(idx_c)
            sr[sys], sc[sys] = sc[sys], sr[sys]
            new_r = _tuple_to_index(tuple(sr), dims)
            new_c = _tuple_to_index(tuple(sc), dims)
            result[new_r][new_c] = rho[r][c]
    return result


def decompose_young_blocks(rho, d: int = 3, tol: float = 1e-12) -> Dict[str, list[list[complex]]]:
    projectors = _projectors(d)
    blocks: Dict[str, list[list[complex]]] = {}
    for label, proj in projectors.items():
        temp = matmul(proj, matmul(rho, proj))
        prob = sum(temp[i][i].real for i in range(len(temp)))
        if prob < tol:
            blocks[label] = []
            continue
        block = [[val / prob for val in row] for row in temp]
        blocks[label] = block
    return blocks


def sector_ppt_scores(
    rho, d: int = 3, pt_sys: int = 0, tol: float = 1e-12
) -> Dict[str, float]:
    scores: Dict[str, float] = {}
    blocks = decompose_young_blocks(rho, d=d, tol=tol)
    for label, block in blocks.items():
        if not block:
            scores[label] = 0.0
            continue
        dims = (d, d, d)
        pt = partial_transpose(block, dims=dims, sys=pt_sys)
        herm = _symmetrize(pt)
        min_eval = _min_eigenvalue(herm)
        scores[label] = float(min_eval)
    return scores


def detect_sector_ppt(rho, d: int = 3, pt_sys: int = 0, tol: float = 1e-12) -> bool:
    scores = sector_ppt_scores(rho, d=d, pt_sys=pt_sys, tol=tol)
    return any(score < -tol for score in scores.values())


def _index_to_tuple(index: int, dims: Tuple[int, ...]):
    coords = []
    for dim in reversed(dims):
        coords.append(index % dim)
        index //= dim
    return tuple(reversed(coords))


def _tuple_to_index(coords: Tuple[int, ...], dims: Tuple[int, ...]) -> int:
    index = 0
    for coord, dim in zip(coords, dims):
        index = index * dim + coord
    return index


def _symmetrize(matrix):
    dim = len(matrix)
    result = zeros(dim, dim)
    for i in range(dim):
        for j in range(dim):
            result[i][j] = 0.5 * (matrix[i][j] + matrix[j][i].conjugate())
    return result


def _matvec(matrix, vec):
    return [sum(matrix[r][c] * vec[c] for c in range(len(vec))) for r in range(len(matrix))]


def _rayleigh(matrix, vec):
    v_mat = _matvec(matrix, vec)
    num = sum(v.conjugate() * w for v, w in zip(vec, v_mat))
    den = sum(v.conjugate() * v for v in vec)
    return num / den if den else 0.0


def _power_extreme(matrix, tol: float = 1e-10, iters: int = 80):
    dim = len(matrix)
    vec = [1.0 / (dim**0.5) for _ in range(dim)]
    for _ in range(iters):
        w = _matvec(matrix, vec)
        norm = vec_norm(w)
        if norm < tol:
            break
        vec = [val / norm for val in w]
    return _rayleigh(matrix, vec).real


def _min_eigenvalue(matrix, tol: float = 1e-10, samples: int = 48):
    dim = len(matrix)
    neg_matrix = [[-val for val in row] for row in matrix]
    candidates = [_power_extreme(matrix, tol=tol), -_power_extreme(neg_matrix, tol=tol)]

    deterministic = [
        [1.0 / (dim**0.5) for _ in range(dim)],
        [((-1.0) if i % 2 else 1.0) / (dim**0.5) for i in range(dim)],
    ]
    candidates.extend(_rayleigh(matrix, vec).real for vec in deterministic)

    rng = random.Random(0)
    for _ in range(samples):
        vec = [rng.gauss(0, 1) + 1j * rng.gauss(0, 1) for _ in range(dim)]
        norm = vec_norm(vec)
        if norm < tol:
            continue
        vec = [v / norm for v in vec]
        candidates.append(_rayleigh(matrix, vec).real)
    return min(candidates)


__all__ = [
    "decompose_young_blocks",
    "partial_transpose",
    "sector_ppt_scores",
    "detect_sector_ppt",
]
