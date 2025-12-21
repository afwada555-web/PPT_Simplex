"""Edge-type entanglement witnesses with optional Young symmetry constraints."""

from __future__ import annotations

import math
import random
from typing import Dict, List, Tuple

from young_simplex.youngsym import linalg

Matrix = List[List[complex]]
Vector = List[complex]


def partial_transpose(rho: Matrix, cut: str, d: int) -> Matrix:
    """Return the partial transpose of ``rho`` with respect to subsystem ``cut``.

    Supports bipartite (``d`` x ``d``) and tripartite (``d`` x ``d`` x ``d``)
    systems.  The input is symmetrised to guard against numerical drift.
    """

    rho = _hermitian_part(rho)
    dim = len(rho)

    if dim == d * d:
        return _partial_transpose_bipartite(rho, cut, d)
    if dim == d ** 3:
        return _partial_transpose_tripartite(rho, cut, d)
    raise ValueError("Matrix dimension does not match a bipartite or tripartite system")


def projector_onto_kernel(A: Matrix, tol: float = 1e-10) -> Matrix:
    """Projector onto the numerical kernel of Hermitian matrix ``A``."""

    H = _hermitian_part(A)
    basis = _nullspace_basis(H, tol=tol)
    if not basis:
        return linalg.zeros(len(H), len(H))
    ortho = _orthonormalize(basis, tol=tol)
    proj = linalg.zeros(len(H), len(H))
    for vec in ortho:
        outer = [[v * w.conjugate() for w in vec] for v in vec]
        proj = _mat_add(proj, outer)
    return _hermitian_part(proj)


def build_edge_witness(
    rho: Matrix, cut: str = "B", tol: float = 1e-10, epsilon_trials: int = 5000
) -> Matrix:
    """Construct a standard edge witness for ``rho``.

    The witness is ``P + Q^Gamma`` where ``P`` projects onto the kernel of
    ``rho`` and ``Q`` onto the kernel of the partial transpose.  A numerical
    epsilon shift is subtracted based on Monte Carlo over product states.
    """

    d, parties = _infer_local_dimension(len(rho))
    rho_h = _hermitian_part(rho)
    rho_pt = partial_transpose(rho_h, cut=cut, d=d)

    P = projector_onto_kernel(rho_h, tol=tol)
    Q = projector_onto_kernel(rho_pt, tol=tol)

    W0 = _hermitian_part(_mat_add(P, partial_transpose(Q, cut=cut, d=d)))
    eps = _estimate_epsilon(W0, d=d, parties=parties, trials=epsilon_trials)
    return _hermitian_part(_mat_add(W0, _scalar_mul(linalg.eye(len(W0)), -eps)))


def build_young_constrained_edge_witness(
    rho: Matrix,
    young_projectors: Dict[str, Matrix],
    cut: str = "B",
    tol: float = 1e-10,
    epsilon_trials: int = 50000,
) -> Tuple[Matrix, Dict[str, float]]:
    """Edge witness evaluated independently in each Young sector."""

    d, parties = _infer_local_dimension(len(rho))
    rho_h = _hermitian_part(rho)

    witness_total = linalg.zeros(len(rho_h), len(rho_h))
    epsilons: Dict[str, float] = {}

    for label, projector in young_projectors.items():
        Pi = _hermitian_part(projector)
        block = _hermitian_part(_matmul(Pi, _matmul(rho_h, Pi)))
        weight = block_trace(block).real
        if weight < tol:
            epsilons[label] = 0.0
            continue

        P = projector_onto_kernel(block, tol=tol)
        block_pt = partial_transpose(block, cut=cut, d=d)
        Q = projector_onto_kernel(block_pt, tol=tol)

        W0 = _hermitian_part(_mat_add(P, partial_transpose(Q, cut=cut, d=d)))
        W0 = _hermitian_part(_matmul(Pi, _matmul(W0, Pi)))
        eps = _estimate_epsilon(W0, d=d, parties=parties, trials=epsilon_trials, projector=Pi)
        epsilons[label] = eps

        witness_sector = _hermitian_part(_mat_add(W0, _scalar_mul(Pi, -eps)))
        witness_total = _mat_add(witness_total, witness_sector)

    return _hermitian_part(witness_total), epsilons


def _partial_transpose_bipartite(rho: Matrix, cut: str, d: int) -> Matrix:
    result = linalg.zeros(d * d, d * d)
    for r in range(d * d):
        i, j = divmod(r, d)
        for c in range(d * d):
            k, l = divmod(c, d)
            if cut == "A":
                new_r = k * d + j
                new_c = i * d + l
            elif cut == "B":
                new_r = i * d + l
                new_c = k * d + j
            else:
                raise ValueError("cut must be 'A' or 'B' for bipartite systems")
            result[new_r][new_c] = rho[r][c]
    return _hermitian_part(result)


def _partial_transpose_tripartite(rho: Matrix, cut: str, d: int) -> Matrix:
    dims = (d, d, d)
    result = linalg.zeros(d ** 3, d ** 3)
    for r in range(d ** 3):
        idx_r = _index_to_tuple(r, dims)
        for c in range(d ** 3):
            idx_c = _index_to_tuple(c, dims)
            a = list(idx_r)
            b = list(idx_c)
            if cut == "A":
                a[0], b[0] = b[0], a[0]
            elif cut == "B":
                a[1], b[1] = b[1], a[1]
            elif cut == "C":
                a[2], b[2] = b[2], a[2]
            else:
                raise ValueError("cut must be 'A', 'B' or 'C' for tripartite systems")
            new_r = _tuple_to_index(tuple(a), dims)
            new_c = _tuple_to_index(tuple(b), dims)
            result[new_r][new_c] = rho[r][c]
    return _hermitian_part(result)


def _nullspace_basis(matrix: Matrix, tol: float = 1e-10) -> List[Vector]:
    """Return a basis for the numerical nullspace using row-reduction."""

    mat = [row[:] for row in matrix]
    rows = len(mat)
    cols = len(mat[0]) if mat else 0
    pivot_cols: List[int] = []
    pivot_rows: List[int] = []
    r = 0

    for c in range(cols):
        pivot = None
        pivot_val = 0.0
        for i in range(r, rows):
            val = abs(mat[i][c])
            if val > pivot_val + tol:
                pivot = i
                pivot_val = val
        if pivot is None or pivot_val < tol:
            continue
        mat[r], mat[pivot] = mat[pivot], mat[r]
        factor = mat[r][c]
        mat[r] = [v / factor for v in mat[r]]
        for i in range(rows):
            if i == r:
                continue
            factor = mat[i][c]
            if abs(factor) < tol:
                continue
            mat[i] = [val - factor * base for val, base in zip(mat[i], mat[r])]
        pivot_cols.append(c)
        pivot_rows.append(r)
        r += 1
        if r == rows:
            break

    free_cols = [c for c in range(cols) if c not in pivot_cols]
    basis: List[Vector] = []
    for free in free_cols:
        vec = [0.0j for _ in range(cols)]
        vec[free] = 1.0
        for prow, pcol in enumerate(pivot_cols):
            vec[pcol] = -mat[prow][free]
        basis.append(vec)
    return basis


def _orthonormalize(vectors: List[Vector], tol: float = 1e-10) -> List[Vector]:
    ortho: List[Vector] = []
    for vec in vectors:
        w = vec[:]
        for basis in ortho:
            overlap = sum(a.conjugate() * b for a, b in zip(basis, w))
            w = [val - overlap * b for val, b in zip(w, basis)]
        norm = linalg.vec_norm(w)
        if norm > tol:
            ortho.append([val / norm for val in w])
    return ortho


def _estimate_epsilon(
    W0: Matrix,
    d: int,
    parties: int,
    trials: int,
    projector: Matrix | None = None,
) -> float:
    rng = random.Random(0)
    min_val = float("inf")
    for _ in range(trials):
        psi = _random_product_state(d, parties, rng)
        if projector is not None:
            psi = _matvec(projector, psi)
            norm = linalg.vec_norm(psi)
            if norm < 1e-12:
                continue
            psi = [val / norm for val in psi]
        v = _matvec(W0, psi)
        val = sum(a.conjugate() * b for a, b in zip(psi, v)).real
        if val < min_val:
            min_val = val
    return max(0.0, min_val)


def _random_product_state(d: int, parties: int, rng: random.Random) -> Vector:
    vecs = []
    for _ in range(parties):
        comp = [rng.gauss(0, 1) + 1j * rng.gauss(0, 1) for _ in range(d)]
        norm = linalg.vec_norm(comp)
        vecs.append([v / norm for v in comp])
    state = vecs[0]
    for vec in vecs[1:]:
        state = linalg.kron_vectors(state, vec)
    return state


def _infer_local_dimension(dim: int) -> Tuple[int, int]:
    d2 = int(round(math.sqrt(dim)))
    if d2 * d2 == dim:
        return d2, 2
    d3 = int(round(dim ** (1 / 3)))
    if d3 ** 3 == dim:
        return d3, 3
    raise ValueError("Dimension is not a perfect square or cube")


def _hermitian_part(matrix: Matrix) -> Matrix:
    dim = len(matrix)
    result = linalg.zeros(dim, dim)
    for i in range(dim):
        for j in range(dim):
            result[i][j] = 0.5 * (matrix[i][j] + matrix[j][i].conjugate())
    return result


def _mat_add(a: Matrix, b: Matrix) -> Matrix:
    return [[x + y for x, y in zip(row_a, row_b)] for row_a, row_b in zip(a, b)]


def _scalar_mul(a: Matrix, scalar: float) -> Matrix:
    return [[scalar * val for val in row] for row in a]


def _matmul(a: Matrix, b: Matrix) -> Matrix:
    return linalg.matmul(a, b)


def _matvec(matrix: Matrix, vec: Vector) -> Vector:
    return [sum(matrix[r][c] * vec[c] for c in range(len(vec))) for r in range(len(matrix))]


def _index_to_tuple(index: int, dims: Tuple[int, ...]) -> Tuple[int, ...]:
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


def block_trace(matrix: Matrix) -> complex:
    return linalg.trace(matrix)


__all__ = [
    "partial_transpose",
    "projector_onto_kernel",
    "build_edge_witness",
    "build_young_constrained_edge_witness",
]

