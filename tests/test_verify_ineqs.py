import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1] / "src"
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from guard import ensure_no_float
from inequalities.verify_ineqs import (
    CutInequalityResult,
    DeterminantCutResult,
    verify_expected_inequalities,
)


def test_verify_expected_inequalities_pass():
    results = verify_expected_inequalities()
    assert results, "Expected inequality results"
    assert any(isinstance(res, DeterminantCutResult) for res in results)
    for result in results:
        assert result.status == "PASS"
        if isinstance(result, CutInequalityResult):
            assert not result.missing
            assert not result.extra
            for match in result.matches:
                ensure_no_float(match.expr, context="matched inequality expression")
        else:
            assert result.expected_names == ["H1", "H2", "H3", "H4", "H5"]
            assert not result.missing
            assert not result.extra
            for match in result.matches:
                ensure_no_float(match.expr, context="determinant inequality expression")
