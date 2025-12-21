import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1] / "src"
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import sympy as sp
import pytest

from guard import ensure_no_float
from inequalities.ppt_from_blocks import ppt_inequalities_from_blocks
from verify import get_blocks_for_cut, get_ppt_inequalities_for_cut


_SUPPORTED_CUTS = ["12|34", "1|234", "13|24"]


def test_ppt_inequalities_are_exact_and_nonempty():
    for cut in _SUPPORTED_CUTS:
        inequalities = get_ppt_inequalities_for_cut(cut)
        assert inequalities, f"No inequalities returned for cut {cut}"
        for expr in inequalities:
            ensure_no_float(expr, context=f"ppt inequality for cut {cut}")


def test_determinant_inequality_emitted_for_13_24():
    blocks = get_blocks_for_cut("13|24")
    first_two_by_two = None
    for block in blocks:
        if block.matrix.shape == (2, 2):
            first_two_by_two = block
            break
    if first_two_by_two is None:
        pytest.skip("No 2x2 block available for cut 13|24")

    inequalities = ppt_inequalities_from_blocks([first_two_by_two])
    a = first_two_by_two.matrix[0, 0]
    b = first_two_by_two.matrix[0, 1]
    c = first_two_by_two.matrix[1, 1]
    determinant = sp.together(sp.cancel(a * c - b * b))
    ensure_no_float(determinant, context="expected determinant inequality 13|24")

    assert any(sp.simplify(expr - determinant) == 0 for expr in inequalities)
