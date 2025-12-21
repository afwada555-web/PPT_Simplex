import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1] / "src"
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import sympy as sp

from young_simplex.inequalities.det26_implication import det26_certificate


def test_det26_certificate_has_scalar_witness():
    cert = det26_certificate()

    assert cert.scalar_blocks, "expected scalar blocks for cut 13|24"
    assert cert.multiples_of_L or cert.multiples_of_L_minus_2, "no multiples detected"

    witnesses = []
    for scalar, scale in cert.multiples_of_L:
        if scale < 0:
            witnesses.append((scalar, scale))
    for scalar, scale in cert.multiples_of_L_minus_2:
        if scale > 0:
            witnesses.append((scalar, scale))

    assert witnesses, "det[26] negativity should flip some scalar block negative"

    L = cert.L
    det_expr = sp.simplify(cert.det26 * 3240)
    assert sp.simplify(det_expr - L * (L - 2)) == 0
