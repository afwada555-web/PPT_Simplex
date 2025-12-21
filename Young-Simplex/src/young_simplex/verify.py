"""Exact PPT reconstruction helpers with explanatory comments.

This module assembles the symbolic partial transpose (PT) of
permutation-invariant four-qutrit states and checks that it matches the block
structure predicted by Schur–Weyl symmetry. The code is intentionally minimal:
all arithmetic is rational, and only the cuts relevant to the paper
(``12|34``, ``1|234``, ``13|24``) are supported. The helpers here are used by
the CLI and the inequality matching routines to verify that
``P^{-1} * PT_def * P`` decomposes into the expected blocks and that the block
entries reproduce the analytic PPT inequalities.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from typing import Dict, List, Literal, Tuple

import sympy as sp

from young_simplex.guard import FloatDetectedError, ensure_no_float
from young_simplex.blocks.reconstruct import Block, reconstruct_direct_sum
from young_simplex.inequalities.ppt_from_blocks import ppt_inequalities_from_blocks
from young_simplex.youngsym.pt_omegas_exact import build_pt_omegas_exact

_LABELS_FALLBACK = ["211", "22", "31", "4"]


BlockMode = Literal["diag", "struct"]


def _simpl0(expr: sp.Expr) -> sp.Expr:
    """Canonical simplification helper: cancel -> together.

    The sequence ``cancel`` then ``together`` keeps rational expressions in a
    predictable shape so that exact equality checks behave deterministically.
    """

    return sp.together(sp.cancel(expr))


def count_offdiag_nnz(M: sp.Matrix) -> int:
    """Count nonzero off-diagonal entries after exact simplification.

    Parameters
    ----------
    M:
        A symbolic matrix already expected to be block diagonal once expressed
        in the correct basis.

    Returns
    -------
    int
        The number of off-diagonal entries that remain nonzero after exact
        rational simplification. When this count is zero we know every row/col
        pair belongs to an independent block and may be checked separately.

    Notes
    -----
    All arithmetic is performed with SymPy ``Rational`` objects. Encountering a
    ``Float`` is treated as an error so that the verification never silently
    degrades into numerical approximations.
    """

    ensure_no_float(M, context="count_offdiag_nnz input matrix")

    count = 0
    for i in range(M.rows):
        for j in range(M.cols):
            if i == j:
                continue
            entry = _simpl0(M[i, j])
            entry = sp.simplify(entry)
            entry = _simpl0(entry)
            ensure_no_float(entry, context="count_offdiag_nnz entry")
            if entry != 0:
                count += 1
    return count


def parse_scalar(x):
    """Parse scalars exactly, mirroring the original verification script.

    The helper defends against accidental float inputs by round-tripping
    through ``sympy.Rational``. This keeps the PT matrix identical to the
    analytic one rather than a numerical approximation.
    """

    if isinstance(x, (int, sp.Integer, sp.Rational)):
        return sp.Rational(x)
    if isinstance(x, str):
        return sp.Rational(x)
    return sp.Rational(str(x))


def _build_pt_omegas(cut_key: str) -> Dict[str, sp.Matrix]:
    """Construct exact PT ``Ω`` blocks for the requested cut.

    Parameters
    ----------
    cut_key:
        Normalized cut identifier such as ``"12_34"``.

    Returns
    -------
    Dict[str, sp.Matrix]
        A mapping from irreducible representation labels to their partial
        transpose matrices. The matrices are fully rational so later equality
        checks remain exact.
    """
    if cut_key == "13_24":
        from young_simplex.youngsym.pt_utils_exact import partial_transpose_exact
        from young_simplex.youngsym.young_projectors_exact import build_omegas_exact

        omegas = build_omegas_exact(d=3)
        ensure_no_float(omegas, context="young projectors (cut 13|24)")

        pt_omegas = {
            label: partial_transpose_exact(omega, d=3, n=4, subsys=(0, 2))
            for label, omega in omegas.items()
        }
        ensure_no_float(pt_omegas, context="partial transpose omegas (cut 13|24)")
        return pt_omegas

    return build_pt_omegas_exact(cut_key)


def _pt_matrix(weights: Dict[str, sp.Expr], cut_key: str) -> sp.Matrix:
    """Build ``ρ(w)^{T_X}`` symbolically for a bipartition.

    Parameters
    ----------
    weights:
        Weights in the Young simplex (four nonnegative coefficients summing to
        one) keyed by irreducible labels.
    cut_key:
        Normalized cut identifier such as ``"12_34"``.

    Returns
    -------
    sympy.Matrix
        The partial transpose matrix in the computational basis, expressed as a
        rational linear combination of the ``Ω`` blocks.
    """
    omegas = _build_pt_omegas(cut_key)
    ensure_no_float(omegas, context="partial transpose omegas")

    acc: sp.Matrix | None = None
    for label, omega in omegas.items():
        if label not in weights:
            continue
        acc = omega * weights[label] if acc is None else acc + omega * weights[label]
    if acc is None:
        raise AssertionError("No overlapping labels between weights and omegas")
    ensure_no_float(acc, context="partial transpose matrix")
    return acc


def _normalize_cut(cut: str) -> str:
    """Convert user-facing cut notation into the internal key format."""
    if cut == "12|34":
        return "12_34"
    if cut == "1|234":
        return "1_234"
    if cut == "13|24":
        return "13_24"
    raise ValueError(
        "Only the 12|34, 1|234, and 13|24 cuts are supported in this repro module"
    )


def _default_weights(labels: List[str]) -> Dict[str, sp.Symbol]:
    """Return symbolic weights ``w_label`` for each irreducible label."""

    return {label: sp.symbols(f"w_{label}") for label in labels}


def _block_stats(blocks: List[Block]) -> Dict[str, int]:
    """Return a summary count keyed by ``"rowsxcols"`` strings.

    The summary is used purely for human-readable logging so that readers can
    see at a glance how many independent blocks of each size were detected.
    """

    stats: Dict[str, int] = {}
    for block in blocks:
        key = f"{block.matrix.rows}x{block.matrix.cols}"
        stats[key] = stats.get(key, 0) + block.multiplicity
    return stats


def _max_denominator_digits(matrix: sp.Matrix) -> int:
    """Return the maximum decimal digit length among rational denominators.

    This is a coarse health check: large denominators usually indicate that a
    simplification went wrong or a float snuck in, so reporting the maximum
    denominator size helps the CLI surface suspicious outputs.
    """

    ensure_no_float(matrix, context="denominator scan input matrix")
    max_digits = 0
    for row in range(matrix.rows):
        for col in range(matrix.cols):
            entry = _simpl0(matrix[row, col])
            ensure_no_float(entry, context="denominator scan entry")
            if isinstance(entry, (sp.Rational, sp.Integer)):
                _num, den = entry.as_numer_denom()
                max_digits = max(max_digits, len(str(abs(den))))
    return max_digits


def _weights_from_point(
    w_point: Tuple[sp.Rational, sp.Rational, sp.Rational, sp.Rational]
) -> Dict[str, sp.Rational]:
    """Normalize a concrete weight tuple onto the simplex.

    The input is a four-tuple ``(w4, w31, w22, w211)`` that may not sum to one.
    The output rescales the tuple so that the four weights add up exactly to
    one, ensuring the PT matrix uses a physical probability distribution.
    """
    w4, w31, w22, w211 = w_point
    total = w4 + w31 + w22 + w211
    weights = {
        "4": _simpl0(w4 / total),
        "31": _simpl0(w31 / total),
        "22": _simpl0(w22 / total),
        "211": _simpl0(w211 / total),
    }
    ensure_no_float(weights, context="normalized weights")
    return weights


@dataclass
class IndexMapDiscoveryResult:
    index_map: tuple[tuple[int, ...], ...]
    matrix: sp.Matrix
    point: Tuple[sp.Rational, sp.Rational, sp.Rational, sp.Rational]
    det_P: sp.Expr


@lru_cache()
def _block_diagonalizer_for_cut_12_34() -> sp.Matrix:
    """Return a rational similarity transform that diagonalizes all PT omegas.

    The same similarity transform diagonalizes every ``Ω`` block for the
    ``12|34`` cut, so applying it converts the PT matrix into a direct sum of
    1×1 blocks. Keeping the transform rational guarantees that the PT entries
    remain exact rather than floating-point approximations.
    """

    omegas = build_pt_omegas_exact("12_34")
    ensure_no_float(omegas, context="partial transpose omegas (diagonalizer)")

    combo = None
    for idx, label in enumerate(sorted(omegas), start=1):
        term = omegas[label] * sp.Integer(idx)
        combo = term if combo is None else combo + term
    assert combo is not None

    P, _ = combo.diagonalize()
    ensure_no_float(P, context="block diagonalizer 12|34")
    return P


@lru_cache()
def _block_diagonalizer_for_cut_1_234() -> sp.Matrix:
    """Return a rational similarity transform that diagonalizes all PT omegas.

    As in the ``12|34`` case, the eigenbasis shared by all ``Ω`` blocks produces
    only 1×1 blocks, which is why the positivity check later reduces to simple
    scalar inequalities.
    """

    omegas = build_pt_omegas_exact("1_234")
    ensure_no_float(omegas, context="partial transpose omegas (diagonalizer)")

    combo = None
    for idx, label in enumerate(sorted(omegas), start=1):
        term = omegas[label] * sp.Integer(idx)
        combo = term if combo is None else combo + term
    assert combo is not None

    P, _ = combo.diagonalize()
    ensure_no_float(P, context="block diagonalizer 1|234")
    return P


@lru_cache()
def _block_diagonalizer_for_cut_13_24() -> sp.Matrix:
    """Return the saved rational similarity transform for the 13|24 cut.

    The diagonalizer is precomputed and stored in ``assets`` because deriving it
    on the fly is expensive. It is still purely rational, so multiplying by it
    performs an exact change of basis.
    """

    from young_simplex.assets.block_diag_13_24 import P13_24

    P = sp.Matrix(P13_24)
    ensure_no_float(P, context="block diagonalizer 13|24")
    return P


def _block_basis_matrix_13_24(
    weights: Dict[str, sp.Expr]
) -> tuple[sp.Matrix, sp.Matrix, sp.Matrix, sp.Matrix]:
    """Express the PT matrix for the ``13|24`` cut in the block-adapted basis.

    Parameters
    ----------
    weights:
        Symbolic weights in the Young simplex.

    Returns
    -------
    tuple[sympy.Matrix, sympy.Matrix, sympy.Matrix, sympy.Matrix]
        The PT matrix in the block basis (``pt_bd``), the same matrix in the
        computational basis (``pt_def``), the similarity transform ``P``, and
        its inverse. Returning both ``pt_def`` and ``pt_bd`` lets readers follow
        the exact change of basis that preserves eigenvalues.
    """
    P = _block_diagonalizer_for_cut_13_24()
    P_inv = P.inv()
    ensure_no_float(P_inv, context="block diagonalizer inverse 13|24")

    pt_def = _pt_matrix(weights, "13_24")
    ensure_no_float(pt_def, context="partial transpose matrix (cut 13|24)")

    block_basis = P_inv * pt_def * P
    ensure_no_float(block_basis, context="block-basis partial transpose 13|24")
    return block_basis, pt_def, P, P_inv


def _load_index_map_13_24() -> tuple[tuple[int, ...], ...]:
    """Load the saved partition of indices belonging to each block."""
    from young_simplex.assets.index_map_13_24 import INDEX_MAP_13_24

    return tuple(tuple(int(item) for item in block) for block in INDEX_MAP_13_24)


def discover_index_map_13_24(
    w_point: Tuple[sp.Rational, sp.Rational, sp.Rational, sp.Rational]
) -> IndexMapDiscoveryResult:
    """Discover which matrix entries couple together for the ``13|24`` cut.

    A single rational weight choice suffices to identify the sparsity pattern of
    ``P^{-1} * PT * P``. The routine builds a graph where vertices correspond to
    basis states and edges connect entries with nonzero off-diagonal coupling.
    Each connected component is one block. This is saved so that later
    verifications can extract the same block structure without rediscovering it.
    """
    weights = _weights_from_point(w_point)
    block_basis, _, P, _ = _block_basis_matrix_13_24(weights)

    det_P = _simpl0(P.det(method="berkowitz"))
    ensure_no_float(det_P, context="determinant 13|24")
    if det_P == 0:
        raise AssertionError("Block diagonalizer P13_24 is singular")

    n = block_basis.rows
    edges = [set() for _ in range(n)]

    for row in range(n):
        for col in range(row + 1, n):
            expr = _simpl0(block_basis[row, col])
            ensure_no_float(expr, context="block entry during graph construction")
            if expr != 0:
                edges[row].add(col)
                edges[col].add(row)

    visited: set[int] = set()
    components: list[tuple[int, ...]] = []

    for start in range(n):
        if start in visited:
            continue
        stack = [start]
        component: list[int] = []
        while stack:
            node = stack.pop()
            if node in visited:
                continue
            visited.add(node)
            component.append(node)
            stack.extend(sorted(edges[node], reverse=True))
        components.append(tuple(sorted(component)))

    components.sort(key=lambda block: (len(block), block))
    index_map = tuple(components)

    for idx_a, block_a in enumerate(index_map):
        for block_b in index_map[idx_a + 1 :]:
            for i in block_a:
                for j in block_b:
                    expr = _simpl0(block_basis[i, j])
                    ensure_no_float(expr, context="sterilization check 13|24")
                    if expr != 0:
                        raise AssertionError(
                            f"Found coupling between blocks at ({i}, {j}): {expr}"
                        )

    return IndexMapDiscoveryResult(
        index_map=index_map, matrix=block_basis, point=w_point, det_P=det_P
    )


def _structural_index_map_13_24() -> tuple[tuple[int, ...], ...]:
    """Return a deterministic 2×2-friendly partition for the ``13|24`` cut."""

    pairs: list[tuple[int, ...]] = []
    for start in range(0, 72, 2):
        pairs.append((start, start + 1))
    singles = [(idx,) for idx in range(72, 81)]
    return tuple(pairs + singles)


def _blocks_for_cut(cut_key: str, *, block_mode: BlockMode = "diag") -> List[Block]:
    if cut_key == "12_34":
        return _blocks_for_cut_12_34()
    if cut_key == "1_234":
        return _blocks_for_cut_1_234()
    if cut_key == "13_24":
        return _blocks_for_cut_13_24(block_mode=block_mode)
    raise ValueError(
        "Only the 12|34, 1|234, and 13|24 cuts are supported in this repro module"
    )


def _blocks_for_cut_12_34() -> List[Block]:
    """Exact 1x1 blocks for the 12|34 cut in a joint eigenbasis.

    The PT matrix is diagonal in the shared eigenbasis of the ``Ω`` blocks, so
    each block is just a single entry. The cut therefore contributes only scalar
    positivity checks.
    """

    labels: List[str] = list(_LABELS_FALLBACK)
    weights = _default_weights(labels)

    P = _block_diagonalizer_for_cut_12_34()
    P_inv = P.inv()
    ensure_no_float(P_inv, context="block diagonalizer inverse 12|34")

    pt_block_basis = P_inv * _pt_matrix(weights, "12_34") * P
    ensure_no_float(pt_block_basis, context="partial transpose in block basis")

    blocks: List[Block] = []
    for row in range(pt_block_basis.rows):
        for col in range(pt_block_basis.cols):
            if row != col and pt_block_basis[row, col] != 0:
                raise AssertionError("Partial transpose is not diagonal in the block basis")
    for idx in range(pt_block_basis.rows):
        entry = sp.simplify(pt_block_basis[idx, idx])
        ensure_no_float(entry, context="block entry 12|34")
        blocks.append(Block(matrix=sp.Matrix([[entry]]), multiplicity=1))

    return blocks


def _blocks_for_cut_1_234() -> List[Block]:
    """Exact 1x1 blocks for the 1|234 cut extracted from the TeX listing.

    Only the scalar blocks are needed because the shared eigenbasis again makes
    the PT matrix diagonal. The expressions come directly from the symbolic
    derivation exported to TeX so that this repro stays synchronized with the
    paper.
    """

    labels: List[str] = list(_LABELS_FALLBACK)
    weights = _default_weights(labels)

    # See docs/overleaf/pt_blocks_1_234.tex (generated by
    # scripts/generate_pt_block_tex.py) for the source of these formulas. Only
    # the 1x1 blocks are included here.
    block_entries = [
        -sp.Rational(1, 72) * weights["211"]
        - sp.Rational(1, 16) * weights["22"]
        + sp.Rational(1, 24) * weights["31"],
        sp.Rational(1, 24) * weights["211"]
        + sp.Rational(1, 48) * weights["22"]
        + sp.Rational(1, 120) * weights["31"],
        sp.Rational(1, 9) * weights["211"],
        sp.Rational(1, 60) * weights["31"] + sp.Rational(1, 60) * weights["4"],
        -sp.Rational(1, 24) * weights["211"]
        + sp.Rational(1, 16) * weights["22"]
        + sp.Rational(1, 72) * weights["31"],
        -sp.Rational(1, 90) * weights["31"] + sp.Rational(1, 10) * weights["4"],
    ]

    multiplicities = [6, 30, 3, 24, 12, 6]

    blocks: List[Block] = []
    for entry, multiplicity in zip(block_entries, multiplicities):
        simplified = sp.simplify(entry)
        ensure_no_float(simplified, context="block entry 1|234")
        blocks.append(Block(matrix=sp.Matrix([[simplified]]), multiplicity=multiplicity))

    return blocks


def _blocks_for_cut_13_24(*, block_mode: BlockMode = "diag") -> List[Block]:
    """Extract exact blocks for the 13|24 cut using the saved index map.

    The ``13|24`` cut contains higher-dimensional blocks, so we slice the PT
    matrix according to the precomputed index map to obtain each independent
    block. The slicing uses the block basis (not the computational basis) so the
    resulting matrices are already decoupled.
    """

    w4, w31, w22, w211 = sp.symbols("w4 w31 w22 w211")
    weights = {"4": w4, "31": w31, "22": w22, "211": w211}
    pt_block_basis, _, _, _ = _block_basis_matrix_13_24(weights)

    index_map = _load_index_map_13_24() if block_mode == "diag" else _structural_index_map_13_24()
    blocks: List[Block] = []
    for block_indices in index_map:
        block_matrix = pt_block_basis.extract(block_indices, block_indices)
        block_matrix = block_matrix.applyfunc(_simpl0)
        ensure_no_float(block_matrix, context="block matrix 13|24")
        blocks.append(Block(matrix=block_matrix, multiplicity=1))

    return blocks


def _compute_verification_payload_13_24(*, block_mode: BlockMode = "diag") -> Dict[str, object]:
    """Assemble comparison artifacts for the ``13|24`` cut.

    The payload includes the PT matrix in the computational basis (``pt_def``),
    its similarity-transformed, block-diagonal version (``pt_bd``), the matrix
    reconstructed from independently extracted blocks, and their difference in
    both block and computational bases. A zero difference certifies that the
    saved blocks faithfully reproduce the PT for arbitrary symbolic weights and
    that eigenvalues can be read directly from the block slices.
    """
    w4, w31, w22, w211 = sp.symbols("w4 w31 w22 w211")
    weights = {"4": w4, "31": w31, "22": w22, "211": w211}

    pt_block_basis, pt_def_comp, P, P_inv = _block_basis_matrix_13_24(weights)
    # ``offdiag_nnz`` counts the entries that couple different basis vectors. A
    # zero value certifies that the diagonalizer truly isolates independent
    # blocks for all symbolic weights, not just numerically for one example.
    offdiag_nnz = count_offdiag_nnz(pt_block_basis)
    status = "diagonal" if offdiag_nnz == 0 else "NOT diagonal"
    print(f"  - sanity: pt_def_basis offdiag_nnz={offdiag_nnz} ({status})")
    index_map = _load_index_map_13_24() if block_mode == "diag" else _structural_index_map_13_24()

    for idx_a, block_a in enumerate(index_map):
        for block_b in index_map[idx_a + 1 :]:
            for i in block_a:
                for j in block_b:
                    expr = _simpl0(pt_block_basis[i, j])
                    ensure_no_float(expr, context="sterilization check symbolic 13|24")
                    if expr != 0:
                        raise AssertionError(
                            f"Off-block entry ({i},{j}) not sterilized: {expr}"
                        )

    blocks = _blocks_for_cut_13_24(block_mode=block_mode)

    pt_recon = reconstruct_direct_sum(blocks)
    ensure_no_float(pt_recon, context="reconstructed partial transpose matrix 13|24")

    diff_block = pt_block_basis - pt_recon
    # A zero matrix here means every block entry was recovered exactly from the
    # saved slices. Because the entries are rational, ``diff==0`` certifies exact
    # equality rather than up-to-rounding agreement.
    diff_block = diff_block.applyfunc(_simpl0)
    ensure_no_float(diff_block, context="difference matrix 13|24 (block basis)")

    mismatches = []
    for r in range(diff_block.rows):
        for c in range(diff_block.cols):
            if diff_block[r, c] != 0:
                mismatches.append((r, c, diff_block[r, c]))

    if mismatches:
        first = mismatches[0]
        raise AssertionError(
            f"Block reconstruction mismatch at ({first[0]}, {first[1]}): {first[2]}"
        )

    # Compare both sides back in the computational basis to confirm the block
    # reconstruction did not accidentally rely on the diagonalizing basis.
    pt_recon_comp = P * pt_recon * P_inv
    ensure_no_float(pt_recon_comp, context="reconstructed computational basis 13|24")
    ensure_no_float(pt_def_comp, context="definition computational basis 13|24")

    diff_comp = (pt_def_comp - pt_recon_comp).applyfunc(_simpl0)
    ensure_no_float(diff_comp, context="difference computational basis 13|24")

    comp_mismatches = []
    for r in range(diff_comp.rows):
        for c in range(diff_comp.cols):
            if diff_comp[r, c] != 0:
                comp_mismatches.append((r, c, diff_comp[r, c]))

    if comp_mismatches:
        first = comp_mismatches[0]
        raise AssertionError(
            f"Computational basis mismatch at ({first[0]}, {first[1]}): {first[2]}"
        )

    return {
        "cut": "13|24",
        "pt_def": pt_def_comp,
        "pt_bd": pt_block_basis,
        "pt_recon": pt_recon,
        "diff": diff_block,
        "mismatches": [],
        "blocks": blocks,
    }


def _compute_verification_payload(cut: str, *, block_mode: BlockMode = "diag") -> Dict[str, object]:
    """Return the raw symbolic artifacts for a given cut.

    The payload mirrors ``_compute_verification_payload_13_24`` but handles cuts
    where every block is 1×1. It constructs the PT matrix from definitions
    (``pt_def``), applies the exact similarity transform into the block basis
    (``pt_bd``), rebuilds the matrix from the saved blocks, and returns the
    symbolic difference. ``diff==0`` proves the block list is algebraically
    identical to the PT definition while exposing the eigenvalues via the block
    entries.
    """

    if _normalize_cut(cut) == "13_24":
        return _compute_verification_payload_13_24(block_mode=block_mode)

    cut_key = _normalize_cut(cut)
    labels: List[str] = list(_LABELS_FALLBACK)
    weights = _default_weights(labels)

    pt_def = _pt_matrix(weights, cut_key)
    ensure_no_float(pt_def, context="partial transpose matrix")
    pt_bd = pt_def

    if cut_key == "12_34":
        P = _block_diagonalizer_for_cut_12_34()
        P_inv = P.inv()
        ensure_no_float(P_inv, context="block diagonalizer inverse 12|34")
        # ``P^{-1} * PT * P`` expresses the PT in the joint eigenbasis, turning
        # the matrix into independent blocks that can be checked individually.
        pt_bd = P_inv * pt_def * P
        ensure_no_float(pt_bd, context="partial transpose matrix in block basis")
    elif cut_key == "1_234":
        P = _block_diagonalizer_for_cut_1_234()
        P_inv = P.inv()
        ensure_no_float(P_inv, context="block diagonalizer inverse 1|234")
        # The same basis change as above exposes the scalar blocks predicted by
        # representation theory for this cut.
        pt_bd = P_inv * pt_def * P
        ensure_no_float(pt_bd, context="partial transpose matrix in block basis")
    elif cut_key == "13_24":
        P = _block_diagonalizer_for_cut_13_24()
        P_inv = P.inv()
        ensure_no_float(P_inv, context="block diagonalizer inverse 13|24")
        # For the mixed-size blocks in ``13|24``, we still move into the saved
        # block basis before extracting individual submatrices.
        pt_bd = P_inv * pt_def * P
        ensure_no_float(pt_bd, context="partial transpose matrix in block basis")

    blocks = _blocks_for_cut(cut_key)
    if not blocks:
        raise NotImplementedError(
            "Block reconstruction is not yet implemented; add concrete blocks to _stub_blocks_for_cut."
        )

    pt_recon = reconstruct_direct_sum(blocks)
    ensure_no_float(pt_recon, context="reconstructed partial transpose matrix")

    if pt_recon.shape != pt_bd.shape:
        raise ValueError(
            f"Block reconstruction shape {pt_recon.shape} does not match PT definition {pt_bd.shape}"
        )

    # ``diff_raw`` captures the algebraic gap between the definition and the
    # reconstructed direct sum. When this matrix is exactly zero, the block
    # extraction and reconstruction steps are confirmed symbolically.
    diff_raw = pt_bd - pt_recon
    ensure_no_float(diff_raw, context="difference matrix (raw)")

    diff = diff_raw.applyfunc(sp.simplify)
    ensure_no_float(diff, context="difference matrix")

    mismatches = []
    for r in range(diff.rows):
        for c in range(diff.cols):
            val = sp.simplify(diff[r, c])
            if val != 0:
                mismatches.append((r, c, val))
    return {
        "cut": cut,
        "pt_def": pt_def,
        "pt_bd": pt_bd,
        "pt_recon": pt_recon,
        "diff": diff,
        "mismatches": mismatches,
        "blocks": blocks,
    }


@dataclass
class VerificationResult:
    cut: str
    status: str
    dim: int
    block_stats: Dict[str, int]
    float_count: int
    diff_nonzero_count: int
    diff_max_denominator_digits: int
    sample_mismatches: List[tuple[int, int, sp.Expr]]
    message: str


def run_verification(
    cut: str, *, block_mode: BlockMode = "diag", show_diff_k: int = 10
) -> VerificationResult:
    """Run the exact verification for a cut without printing side effects.

    Parameters
    ----------
    cut:
        A bipartition label (``"12|34"``, ``"1|234"``, or ``"13|24"``).
    block_mode:
        ``"diag"`` (default) uses the fully diagonal index map, while ``"struct"``
        keeps paired 2×2 slices for the 13|24 cut.
    show_diff_k:
        How many mismatching entries to return when ``diff`` is nonzero.

    Returns
    -------
    VerificationResult
        A structured summary of the comparison between the PT definition and its
        block reconstruction, including counts of mismatches and denominators.
    """

    try:
        payload = _compute_verification_payload(cut, block_mode=block_mode)
        diff = payload["diff"]
        mismatches = payload["mismatches"]
        blocks: List[Block] = payload["blocks"]
        block_stats = _block_stats(blocks)
        status = "PASS" if not mismatches else "FAIL"
        message = "diff==0" if status == "PASS" else "NONZERO_DIFF"
        diff_den_digits = _max_denominator_digits(diff)
        return VerificationResult(
            cut=cut,
            status=status,
            dim=diff.rows,
            block_stats=block_stats,
            float_count=0,
            diff_nonzero_count=len(mismatches),
            diff_max_denominator_digits=diff_den_digits,
            sample_mismatches=mismatches[:show_diff_k],
            message=message,
        )
    except NotImplementedError as exc:  # pragma: no cover - passthrough to CLI
        return VerificationResult(
            cut=cut,
            status="SKIP",
            dim=0,
            block_stats={},
            float_count=0,
            diff_nonzero_count=0,
            diff_max_denominator_digits=0,
            sample_mismatches=[],
            message=f"NOT_IMPLEMENTED: {exc}",
        )
    except ValueError as exc:  # pragma: no cover - passthrough to CLI
        return VerificationResult(
            cut=cut,
            status="FAIL",
            dim=0,
            block_stats={},
            float_count=0,
            diff_nonzero_count=0,
            diff_max_denominator_digits=0,
            sample_mismatches=[],
            message=f"SHAPE_MISMATCH: {exc}",
        )
    except FloatDetectedError as exc:  # pragma: no cover - passthrough to CLI
        return VerificationResult(
            cut=cut,
            status="FAIL",
            dim=0,
            block_stats={},
            float_count=1,
            diff_nonzero_count=0,
            diff_max_denominator_digits=0,
            sample_mismatches=[],
            message=f"FLOAT_DETECTED: {exc}",
        )
    except Exception as exc:  # pragma: no cover - passthrough to CLI
        return VerificationResult(
            cut=cut,
            status="FAIL",
            dim=0,
            block_stats={},
            float_count=0,
            diff_nonzero_count=0,
            diff_max_denominator_digits=0,
            sample_mismatches=[],
            message=f"EXCEPTION: {exc}",
        )


def verify_cut(cut: str, *, block_mode: BlockMode = "diag") -> Dict[str, object]:
    """Return comparison details for the requested cut.

    The caller receives both the computational-basis PT definition (``pt_def``)
    and its block-basis counterpart (``pt_bd``), the reconstructed version, and
    their difference. Nothing is numerically evaluated, so ``diff==0`` is an
    exact mathematical statement rather than a floating-point heuristic.
    """

    return _compute_verification_payload(cut, block_mode=block_mode)


def get_blocks_for_cut(cut: str, *, block_mode: BlockMode = "diag") -> List[Block]:
    """Expose reconstructed blocks for the requested cut.

    Each block is returned exactly as used in the verification. These matrices
    can then be used to derive PPT inequalities or inspected directly to see how
    the PT decomposes.
    """

    cut_key = _normalize_cut(cut)
    blocks = _blocks_for_cut(cut_key, block_mode=block_mode)
    for block in blocks:
        ensure_no_float(block.matrix, context=f"block matrix for cut {cut}")
    return blocks


def get_ppt_inequalities_for_cut(cut: str, *, block_mode: BlockMode = "diag") -> List[sp.Expr]:
    """Return PPT inequalities derived from the reconstructed blocks.

    The inequalities come from demanding that each block is positive
    semidefinite. Because the blocks are exact rationals, the resulting
    inequalities are symbolic linear constraints in the weights.
    """

    blocks = get_blocks_for_cut(cut, block_mode=block_mode)
    inequalities = ppt_inequalities_from_blocks(blocks)
    for expr in inequalities:
        ensure_no_float(expr, context=f"ppt inequality for cut {cut}")
    return inequalities
