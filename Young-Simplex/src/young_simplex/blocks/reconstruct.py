from __future__ import annotations

from dataclasses import dataclass
from typing import List

import sympy as sp

from young_simplex.guard import ensure_no_float


@dataclass
class Block:
    matrix: sp.Matrix
    multiplicity: int = 1


def reconstruct_direct_sum(blocks: List[Block]) -> sp.Matrix:
    """Reconstruct a block-diagonal matrix from repeated blocks.

    Each ``Block`` is repeated ``multiplicity`` times as a direct sum. Exactness
    is enforced via ``ensure_no_float`` on both the inputs and the final matrix.
    """

    mats: list[sp.Matrix] = []
    for block in blocks:
        if block.multiplicity < 1:
            raise ValueError("Block multiplicity must be at least 1")
        ensure_no_float(block.matrix, context="block.matrix")
        mats.extend([block.matrix] * block.multiplicity)

    result = sp.diag(*mats) if mats else sp.Matrix([])
    ensure_no_float(result, context="reconstructed block matrix")
    return result
