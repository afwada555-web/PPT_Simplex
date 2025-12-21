import pathlib
import sys

import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parents[1] / "src"
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from young_simplex.multiplicities import multiplicities_for
from young_simplex.youngsym.young_projectors_exact import build_projectors_exact


_PARTITIONS = ((4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1))


def test_multiplicities_formula_matches_expected():
    records = multiplicities_for(3, _PARTITIONS)
    expected = {(4,): 15, (3, 1): 45, (2, 2): 12, (2, 1, 1): 9, (1, 1, 1, 1): 0}
    assert {part: int(rec.multiplicity) for part, rec in records.items()} == expected
    assert sum(rec.multiplicity for rec in records.values()) == 3 ** 4


def test_projector_traces_agree_with_formula():
    records = multiplicities_for(3, _PARTITIONS)
    projectors = build_projectors_exact(d=3)
    label_map = {
        (4,): "4",
        (3, 1): "31",
        (2, 2): "22",
        (2, 1, 1): "211",
    }
    for part, rec in records.items():
        if part not in label_map:
            assert rec.multiplicity == 0
            continue
        label = label_map[part]
        tr_val = sp.trace(projectors[label])
        assert tr_val == rec.multiplicity
