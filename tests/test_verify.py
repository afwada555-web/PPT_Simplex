import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1] / "src"
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import sympy as sp

from assets.block_diag_13_24 import P13_24
from assets.index_map_13_24 import INDEX_MAP_13_24
from guard import FloatDetectedError, ensure_no_float
from verify import (
    _blocks_for_cut_12_34,
    _blocks_for_cut_1_234,
    _blocks_for_cut_13_24,
    _normalize_cut,
    count_offdiag_nnz,
    discover_index_map_13_24,
    verify_cut,
)
import pytest


def test_normalize_cut_accepts_1_234():
    assert _normalize_cut("1|234") == "1_234"


def test_normalize_cut_accepts_13_24():
    assert _normalize_cut("13|24") == "13_24"


def test_verify_cut_12_34_matches_direct_sum():
    result = verify_cut("12|34")
    diff = result["diff"]
    assert diff == sp.zeros(*diff.shape)
    assert result["mismatches"] == []


def test_blocks_for_12_34_are_rational():
    blocks = _blocks_for_cut_12_34()
    for blk in blocks:
        ensure_no_float(blk.matrix, context="test block entries")


def test_verify_cut_1_234_matches_direct_sum():
    result = verify_cut("1|234")
    diff = result["diff"]
    assert diff == sp.zeros(*diff.shape)
    assert result["mismatches"] == []


def test_blocks_for_1_234_are_rational():
    blocks = _blocks_for_cut_1_234()
    for blk in blocks:
        ensure_no_float(blk.matrix, context="test block entries 1|234")


def test_block_diagonalizer_13_24_is_rational_and_invertible():
    ensure_no_float(P13_24, context="block diagonalizer asset 13|24")
    matrix = sp.Matrix(P13_24).applyfunc(sp.Rational)
    det = matrix.det(method="berkowitz")
    ensure_no_float(det, context="determinant 13|24")
    assert det != 0


def test_verify_cut_13_24_matches_direct_sum():
    result = verify_cut("13|24")
    diff = result["diff"]
    ensure_no_float(diff, context="difference matrix 13|24")
    assert diff == sp.zeros(*diff.shape)
    assert result["mismatches"] == []


def test_blocks_for_13_24_are_rational():
    blocks = _blocks_for_cut_13_24()
    for blk in blocks:
        ensure_no_float(blk.matrix, context="test block entries 13|24")


def test_discover_index_map_is_deterministic():
    point = (sp.Rational(1), sp.Rational(2), sp.Rational(3), sp.Rational(5, 11))
    result_a = discover_index_map_13_24(point)
    result_b = discover_index_map_13_24(point)
    assert result_a.index_map == result_b.index_map


def test_index_map_asset_has_int_tuples():
    assert isinstance(INDEX_MAP_13_24, tuple)
    for block in INDEX_MAP_13_24:
        assert isinstance(block, tuple)
        for idx in block:
            assert isinstance(idx, int)


def test_verify_cut_13_24_exact_diff_zero():
    result = verify_cut("13|24")
    diff = result["diff"]
    ensure_no_float(diff, context="difference matrix 13|24")
    assert diff == sp.zeros(*diff.shape)
    assert result["mismatches"] == []


def test_pt_def_basis_offdiag_count_matches_reconstruction():
    result = verify_cut("13|24")
    pt_def = result["pt_bd"]
    pt_recon = result["pt_recon"]
    ensure_no_float(pt_def, context="pt_def matrix 13|24")
    ensure_no_float(pt_recon, context="pt_recon matrix 13|24")

    offdiag_def = count_offdiag_nnz(pt_def)
    offdiag_recon = count_offdiag_nnz(pt_recon)

    assert isinstance(offdiag_def, int)
    assert offdiag_def == offdiag_recon


def test_count_offdiag_nnz_raises_on_float():
    matrix = sp.Matrix([[sp.Float(0.0), 1], [0, 0]])
    with pytest.raises(FloatDetectedError):
        count_offdiag_nnz(matrix)
