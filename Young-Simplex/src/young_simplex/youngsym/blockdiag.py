"""Deterministic simultaneous block diagonalization helpers."""
from __future__ import annotations

from typing import Iterable, List, Sequence, Tuple

import numpy as np


def _symmetrize(mat: np.ndarray) -> np.ndarray:
    return (mat + mat.conj().T) / 2.0


def _cluster_indices(values: np.ndarray, tol: float) -> List[np.ndarray]:
    clusters: List[List[int]] = []
    current: List[int] = []
    last_val = None
    for idx, val in enumerate(values):
        if last_val is None or abs(val - last_val) <= tol:
            current.append(idx)
        else:
            clusters.append(current)
            current = [idx]
        last_val = val
    if current:
        clusters.append(current)
    return [np.array(c, dtype=int) for c in clusters]


def _apply_block_unitary(mat: np.ndarray, indices: Sequence[int], u_block: np.ndarray) -> None:
    mat[:, indices] = mat[:, indices] @ u_block
    mat[indices, :] = u_block.conj().T @ mat[indices, :]


def _connected_components(mask: np.ndarray) -> List[np.ndarray]:
    dim = mask.shape[0]
    seen = np.zeros(dim, dtype=bool)
    components: List[np.ndarray] = []
    for i in range(dim):
        if seen[i]:
            continue
        stack = [i]
        comp = []
        seen[i] = True
        while stack:
            node = stack.pop()
            comp.append(node)
            neighbors = np.nonzero(mask[node])[0]
            for nb in neighbors:
                if not seen[nb]:
                    seen[nb] = True
                    stack.append(nb)
        components.append(np.array(sorted(comp), dtype=int))
    return components


def _recursive_split(
    mats: List[np.ndarray], U: np.ndarray, indices: Sequence[int], cluster_tol: float
) -> None:
    if len(indices) <= 1 or not mats:
        return

    rng = np.random.default_rng(0)
    clusters: List[np.ndarray] = [np.array(range(len(indices)), dtype=int)]
    for _ in range(5):
        weights = rng.normal(size=len(mats))
        combo = sum(
            float(w) * _symmetrize(M[np.ix_(indices, indices)])
            for w, M in zip(weights, mats)
        )
        evals, vecs = np.linalg.eigh(combo)
        clusters = _cluster_indices(evals, cluster_tol)
        _apply_block_unitary(U, indices, vecs)
        for M in mats:
            _apply_block_unitary(M, indices, vecs)
        if len(clusters) > 1:
            break

    for cluster in clusters:
        if 1 < len(cluster) < len(indices):
            sub_indices = [indices[i] for i in cluster]
            _recursive_split(mats, U, sub_indices, cluster_tol)


def simultaneous_block_diagonalize(
    matrices: Iterable[np.ndarray], cluster_tol: float = 1e-8, offdiag_tol: float = 1e-10
) -> Tuple[np.ndarray, List[np.ndarray]]:
    """Return a unitary that jointly block diagonalizes the inputs."""

    work_mats = [np.array(M, dtype=complex) for M in matrices]
    if not work_mats:
        raise ValueError("no matrices provided")
    dim = work_mats[0].shape[0]
    for M in work_mats:
        if M.shape != (dim, dim):
            raise ValueError("all matrices must have the same shape")

    combo = sum((k + 1) * _symmetrize(M) for k, M in enumerate(work_mats))
    evals, vecs = np.linalg.eigh(combo)
    U = vecs
    work_mats = [vecs.conj().T @ M @ vecs for M in work_mats]

    transformed = [U.conj().T @ np.array(M, dtype=complex) @ U for M in matrices]

    adjacency = np.zeros((dim, dim), dtype=bool)
    for M in transformed:
        adjacency |= np.abs(M) > offdiag_tol
    np.fill_diagonal(adjacency, False)
    blocks = _connected_components(adjacency)
    return U, blocks


def check_block_diagonal(mat: np.ndarray, blocks: Sequence[np.ndarray], tol: float = 1e-8) -> float:
    mask = np.ones_like(mat, dtype=bool)
    for blk in blocks:
        for i in blk:
            for j in blk:
                mask[i, j] = False
    offblock_norm = np.linalg.norm(mat[mask])
    return float(offblock_norm)


if __name__ == "__main__":
    rng = np.random.default_rng(0)
    block1 = rng.normal(size=(2, 2))
    block2 = rng.normal(size=(2, 2))
    A = np.block(
        [
            [block1 + block1.T, np.zeros((2, 2))],
            [np.zeros((2, 2)), block2 + block2.T],
        ]
    )
    B = np.diag([1.0, 1.0, 2.0, 2.0])
    U, blocks = simultaneous_block_diagonalize([A, B], cluster_tol=1e-6)
    A_bd = U.conj().T @ A @ U
    B_bd = U.conj().T @ B @ U
    print("blocks", [blk.tolist() for blk in blocks])
    print("offdiag A", check_block_diagonal(A_bd, blocks))
    print("offdiag B", check_block_diagonal(B_bd, blocks))
