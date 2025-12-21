import pathlib
import sys

import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parents[1] / "src"
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from blocks.reconstruct import Block, reconstruct_direct_sum


def test_reconstruct_direct_sum_basic_single_entry_repeated():
    block = Block(matrix=sp.Matrix([[2]]), multiplicity=3)
    result = reconstruct_direct_sum([block])
    expected = sp.diag(2, 2, 2)
    assert result == expected


def test_reconstruct_direct_sum_basic_square_blocks():
    mat = sp.Matrix([[1, 2], [3, 4]])
    block = Block(matrix=mat, multiplicity=2)
    result = reconstruct_direct_sum([block])
    expected = sp.diag(mat, mat)
    assert result == expected
