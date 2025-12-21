from __future__ import annotations

import sympy as sp

from young_simplex.blocks.reconstruct import Block
from young_simplex.guard import ensure_no_float


def _normalize(expr: sp.Expr) -> sp.Expr:
    normalized = sp.together(sp.cancel(expr))
    ensure_no_float(normalized, context="normalized PPT inequality")
    return normalized


def _assert_symmetric_2x2(matrix: sp.Matrix) -> None:
    if matrix.shape != (2, 2):
        raise ValueError("Expected a 2x2 matrix for symmetry check")
    diff = sp.simplify(matrix[0, 1] - matrix[1, 0])
    if diff != 0:
        raise ValueError("2x2 block is not symmetric; cannot derive PPT inequalities")


def ppt_inequalities_from_blocks(blocks: list[Block]) -> list[sp.Expr]:
    """Derive PPT inequalities from a list of exact blocks.

    Supported block shapes are 1x1 and 2x2. For a 1x1 block ``[a]`` the
    inequality is ``a >= 0``. For a symmetric 2x2 block ``[[a, b], [b, c]]`` the
    inequalities are ``a >= 0``, ``c >= 0``, and ``a*c - b*b >= 0``.
    """

    inequalities: list[sp.Expr] = []
    for block in blocks:
        ensure_no_float(block.matrix, context="block matrix for PPT inequality extraction")
        if block.matrix.shape == (1, 1):
            inequalities.append(_normalize(block.matrix[0, 0]))
            continue

        if block.matrix.shape == (2, 2):
            _assert_symmetric_2x2(block.matrix)
            a = block.matrix[0, 0]
            b = block.matrix[0, 1]
            c = block.matrix[1, 1]
            inequalities.append(_normalize(a))
            inequalities.append(_normalize(c))
            inequalities.append(_normalize(a * c - b * b))
            continue

        raise ValueError("Only 1x1 and 2x2 blocks are supported for PPT inequalities")

    return inequalities
