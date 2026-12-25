#!/usr/bin/env python3
r"""sigma_E1_torus.py — step (E1) for the 1|3 cuts, COMPLETE proof via the
content (torus) grading.  Supersedes the function-field + Nullstellensatz
route of sigma_E1_symbolic.py / sigma_E1_strata_cert.py.

Grading.  Every basis vector of (C³)^{⊗n} has a content n(v) ∈ Z³ (how
many tensor slots carry |0⟩, |1⟩, |2⟩).  Permutation matrices preserve
content, hence so does every element of the group algebra — in particular
Π and F = I−Π are content-block-diagonal, and every row of F is
content-pure.  For the cut {a}|rest the membership pencil is

    N(ψ)[r, c] = F[row_r, ins_a(e_i) col_c],

which is nonzero only when  n(row_r) − m(col_c) = e_i  for the UNIQUE
variable index i = i(r,c).  Therefore N(ψ) is graded by the torus
(C*)³ ∋ t: on the stratum P²_S = {ψ : ψ_i ≠ 0 ⟺ i ∈ S} one has

    N(ψ) = D_row(ψ) · C_S · D_col(ψ)⁻¹,     C_S := Σ_{i∈S} A_i,

with invertible diagonal D's built from monomials in {ψ_i : i ∈ S}
(D_row[r] = ψ^{n_r}, D_col[c] = ψ^{m_c} restricted to S; the grading
relation n_r − m_c = e_{i(r,c)} makes the factorisation exact entrywise).
Hence for EVERY ψ in the stratum:

    ker N(ψ) = D_col(ψ) · ker C_S            (exact, no genericity),

and since M(ψ) = P_[2,1,1] ∘ ins_a(ψ) carries the SAME grading,

    M(ψ) · D_col(ψ) v = E_row(ψ) · (C^M_S v),  E_row invertible diagonal,

so  M(ψ)·ker N(ψ) = 0  ⟺  C^M_S · ker C_S = 0,  a statement about
CONSTANT integer matrices.  P² is the disjoint union of the 7 support
strata (S ranges over nonempty subsets of {0,1,2}), so (E1-1|3) for the
cut is equivalent to the 7 exact kernel inclusions

    ker C_S ⊆ ker C^M_S ,    ∅ ≠ S ⊆ {0,1,2},

verified here over Q with sympy (exact rational nullspace of integer
matrices).  A byproduct: every k×k minor of N is a monomial in (x,y,z)
(each determinant term has the same total Z³-degree Σn_r − Σm_c), which
explains the interpolation observations in sigma_E1_strata_cert.py.

Usage::

    python3 -m tools.numerics.sigma_E1_torus
"""
from __future__ import annotations

import itertools
import json
import os
import time
from typing import Dict, List, Tuple

import numpy as np

from tools.numerics.sigma_exact_counterexample import exact_pi, HD
from tools.numerics.sigma_E1_symbolic import ins_index_map, row_basis, p211_int

IDX = list(itertools.product(range(3), repeat=4))


def content4(flat: int) -> Tuple[int, int, int]:
    t = IDX[flat]
    return (t.count(0), t.count(1), t.count(2))


def cut_E1_torus(site: int, R: np.ndarray, row_ids: List[int],
                 P211: np.ndarray) -> dict:
    """Complete E1 for the 1|3 cut at `site` via the 7 support strata."""
    import sympy

    maps = [ins_index_map(site, i) for i in range(3)]
    A = [R[:, m] for m in maps]                 # 27×27 int
    M = [P211[:, m] for m in maps]              # 81×27 int

    # verify the grading: the supports of A_0, A_1, A_2 are disjoint,
    # and likewise for M (this is the content argument, checked exactly)
    for mats, rows_n in ((A, [content4(j) for j in row_ids]),
                         (M, [content4(j) for j in range(HD)])):
        supp = [np.array([[e != 0 for e in mat[r]] for r in range(mat.shape[0])])
                for mat in mats]
        overlap = (supp[0].astype(int) + supp[1].astype(int)
                   + supp[2].astype(int))
        assert int(overlap.max()) <= 1, "grading violated: overlapping supports"

    report = {"site": site, "strata": []}
    all_ok = True
    for S in [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]:
        CS = sum(A[i] for i in S)
        CMS = sum(M[i] for i in S)
        Msym = sympy.Matrix(27, 27, lambda r, c: int(CS[r, c]))
        ker = Msym.nullspace()                  # exact over Q
        kdim = len(ker)
        ok = True
        if kdim:
            K = sympy.Matrix.hstack(*ker)
            CM = sympy.Matrix(HD, 27, lambda r, c: int(CMS[r, c]))
            ok = (CM * K).is_zero_matrix
        all_ok = all_ok and bool(ok)
        rec = {"support": list(S), "rank": 27 - kdim, "kernel_dim": kdim,
               "M_kernel_zero": bool(ok)}
        report["strata"].append(rec)
        print(f"  site {site} S={S}: rank {27 - kdim}, ker {kdim}, "
              f"M·ker == 0: {ok}")
    report["all_zero"] = bool(all_ok)
    return report


def main() -> None:
    t0 = time.time()
    Pi_num, den = exact_pi(three_factor=os.environ.get("THREE_FACTOR", "") == "1",
                           third_spec=os.environ.get("THIRD_SPEC", ""))
    F = np.eye(HD, dtype=np.int64).astype(object) * den - Pi_num
    # row_basis returns rows of F; recover their indices for contents
    Ff = np.vectorize(float)(F)
    rows, Rf = [], Ff.copy()
    for _ in range(27):
        norms = np.linalg.norm(Rf, axis=1)
        i = int(np.argmax(norms))
        rows.append(i)
        q = Rf[i] / norms[i]
        Rf = Rf - np.outer(Rf @ q, q)
    rows = sorted(rows)
    R = F[rows, :]
    from tools.numerics.sigma_exact_counterexample import bareiss_pd
    ok_rank, _ = bareiss_pd(R @ R.T)
    assert ok_rank, "row basis not independent"
    print(f"R: 27 exact rows of I−Π (indices content-pure), den {den}")
    P211, _ = p211_int()

    reports = []
    for a in range(4):
        print(f"== cut {a}|rest ==")
        reports.append(cut_E1_torus(a, R, rows, P211))
    ok = all(r["all_zero"] for r in reports)
    print(f"\nE1 (1|3 cuts, ALL strata via torus grading): "
          f"{'PROVED' if ok else 'FAILED'}")
    ts = os.environ.get("THIRD_SPEC", "")
    suffix = ("_tf" + ts.replace(":", "_").replace("/", "o")) if ts \
        else ("_3factor" if os.environ.get("THREE_FACTOR", "") == "1" else "")
    out = os.path.join(os.path.dirname(__file__),
                       f"sigma_E1_torus_report{suffix}.json")
    with open(out, "w") as f:
        json.dump({"reports": reports, "all_zero": bool(ok),
                   "elapsed_sec": time.time() - t0}, f, indent=2)
    print(f"report -> {out}  ({time.time() - t0:.1f}s)")


if __name__ == "__main__":
    main()
