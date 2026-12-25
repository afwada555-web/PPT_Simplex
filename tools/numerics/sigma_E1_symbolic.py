#!/usr/bin/env python3
r"""sigma_E1_symbolic.py — step (E1), symbolic part: products across the
1|3 cuts that lie in the rational V have zero [2,1,1]-component.

Setting.  V = range(Π) is the rational generic invariant subspace (profile
(1,2,1,1), dim 54) of sigma_exact_counterexample.exact_pi().  For the cut
{a}|rest a product vector is w = ψ ⊗_a φ with ψ ∈ C³, φ ∈ (C³)^{⊗3}.
Membership w ∈ V reads N(ψ) φ = 0 where

    N(ψ) = ψ_0 A_0 + ψ_1 A_1 + ψ_2 A_2,      A_i = R · ins_a(e_i)

and R is a 27-row integer matrix whose rows span the row space of I−Π
(so R w = 0 ⟺ w ∈ V).  The claim to prove is

    (E1-1|3)   ∀ψ ∀φ:  N(ψ)φ = 0  ⟹  M(ψ)φ = 0,

where M(ψ) = Σ ψ_i M_i and M_i = P_[2,1,1] · ins_a(e_i)  (81×27).

Method.  Work on the affine charts ψ = (1,y,z), (0,1,z), (0,0,1) of P².
On each chart compute the exact nullspace of N over the rational function
field Q(y,z) (sympy DomainMatrix over QQ(y,z)) and check symbolically that
M · (kernel basis) = 0 identically.

Completeness (no strata analysis needed for the M-part).  Let
T(ψ) = [N(ψ); M(ψ)] be the stacked (108×27) pencil.  The function-field
computation shows rank T = rank N = 19 over Q(y,z), hence every 20×20
minor of T — a homogeneous polynomial in (x,y,z) — vanishes on the dense
chart {x=1}, hence identically.  So rank T(ψ) ≤ 19 for EVERY ψ ∈ P².
If in addition rank N(ψ) ≥ 19 everywhere (no rank-drop strata — certified
by sigma_E1_strata_cert.py via a projective Nullstellensatz certificate),
then rank T(ψ) = rank N(ψ) at every ψ, i.e. ker N(ψ) ⊆ ker M(ψ):
every admissible product ψ⊗φ has zero [2,1,1]-component.  Numerically
r_gen = 19 (kernel dimension 8 for every ψ).

Usage::

    python3 -m tools.numerics.sigma_E1_symbolic           # all 4 cuts
    CUT=0 python3 -m tools.numerics.sigma_E1_symbolic     # single cut
"""
from __future__ import annotations

import itertools
import json
import os
import time
from fractions import Fraction
from typing import List, Tuple

import numpy as np

from tools.numerics.sigma_exact_counterexample import exact_pi, HD, S4

IDX = list(itertools.product(range(3), repeat=4))
FLAT = {t: i for i, t in enumerate(IDX)}


def ins_index_map(site: int, i: int) -> np.ndarray:
    """phi flat index (27) -> w flat index (81) for e_i at `site`."""
    comp = [s for s in range(4) if s != site]
    out = np.zeros(27, dtype=int)
    for k, tup in enumerate(itertools.product(range(3), repeat=3)):
        full = [0] * 4
        full[site] = i
        for s, v in zip(comp, tup):
            full[s] = v
        out[k] = FLAT[tuple(full)]
    return out


def row_basis(F: np.ndarray) -> np.ndarray:
    """27 exact integer rows spanning the row space of F (rank 27)."""
    Ff = np.vectorize(float)(F)
    rows, R = [], Ff.copy()
    for _ in range(27):
        norms = np.linalg.norm(R, axis=1)
        i = int(np.argmax(norms))
        rows.append(i)
        q = R[i] / norms[i]
        R = R - np.outer(R @ q, q)
    rows = sorted(rows)
    Rint = F[rows, :]
    # exact rank check: Gram PD via Bareiss
    from tools.numerics.sigma_exact_counterexample import bareiss_pd
    ok, _ = bareiss_pd(Rint @ Rint.T)
    assert ok, "selected rows are not independent"
    return Rint


def p211_int() -> Tuple[np.ndarray, int]:
    """P_[2,1,1] as (integer matrix, denominator 8)."""
    from tools.sigma_extension import sigma_param as sp
    CHI211 = {(): 3, (2,): -1, (2, 2): -1, (3,): 0, (4,): 1}

    def cyclen(p):
        seen, cyc = set(), []
        for a in range(4):
            if a in seen:
                continue
            l, j = 0, a
            while j not in seen:
                seen.add(j); j = p[j]; l += 1
            if l > 1:
                cyc.append(l)
        return tuple(sorted(cyc))

    acc = np.zeros((HD, HD), dtype=object)
    for p in S4:
        ch = CHI211[cyclen(p)]
        if ch:
            acc = acc + ch * sp._perm_matrix(p).astype(np.int64).astype(object)
    return acc, 8      # (3/24) Σ χ U = acc/8


def charts():
    """Affine charts of P²: symbols and ψ-vectors."""
    import sympy
    y, z = sympy.symbols("y z")
    return [((1, y, z), (y, z)), ((0, 1, z), (z,)), ((0, 0, 1), ())]


def cut_E1(site: int, Pi_num: np.ndarray, den: int,
           R: np.ndarray, P211: np.ndarray) -> dict:
    """Symbolic E1 for the 1|3 cut at `site`.  Returns a report dict."""
    import sympy
    from sympy.polys.domains import QQ
    from sympy.polys.matrices import DomainMatrix

    maps = [ins_index_map(site, i) for i in range(3)]
    A = [R[:, m] for m in maps]                 # 27×27 integer
    M = [P211[:, m] for m in maps]              # 81×27 integer (den 8)

    report = {"site": site, "charts": []}
    for psi, syms in charts():
        t0 = time.time()
        if syms:
            dom = QQ.frac_field(*[sympy.Symbol(str(s)) for s in syms])
        else:
            dom = QQ
        gens = {str(s): g for s, g in zip(syms, dom.gens)} if syms else {}

        def lift(c):
            if isinstance(c, int):
                return dom.convert(c)
            return gens[str(c)] if str(c) in gens else dom.convert(int(c))

        # N = Σ psi_i A_i over the function field
        Nrows = []
        for r in range(27):
            row = []
            for cidx in range(27):
                acc = dom.zero
                for i, coeff in enumerate(psi):
                    if coeff == 0:
                        continue
                    aval = int(A[i][r, cidx])
                    if aval == 0:
                        continue
                    acc = acc + lift(coeff) * dom.convert(aval)
                row.append(acc)
            Nrows.append(row)
        Ndm = DomainMatrix(Nrows, (27, 27), dom)

        ker = Ndm.nullspace()                    # rows = kernel basis
        kdim = ker.shape[0]

        # verify M(psi) · ker^T = 0 identically
        Mrows = []
        for r in range(HD):
            row = []
            for cidx in range(27):
                acc = dom.zero
                for i, coeff in enumerate(psi):
                    if coeff == 0:
                        continue
                    mval = int(M[i][r, cidx])
                    if mval == 0:
                        continue
                    acc = acc + lift(coeff) * dom.convert(mval)
                row.append(acc)
            Mrows.append(row)
        Mdm = DomainMatrix(Mrows, (HD, 27), dom)
        prod = Mdm * ker.transpose()
        zero = bool(prod.is_zero_matrix)

        rec = {"psi": str(psi), "kernel_dim": int(kdim),
               "M_kernel_zero": bool(zero),
               "elapsed_sec": round(time.time() - t0, 1)}
        print(f"  site {site} chart ψ={psi}: ker dim {kdim}, "
              f"M·ker == 0: {zero}  ({rec['elapsed_sec']}s)")
        report["charts"].append(rec)
    return report


def main() -> None:
    t0 = time.time()
    print("== exact Π and row basis ==")
    Pi_num, den = exact_pi()
    F = np.eye(HD, dtype=np.int64).astype(object) * den - Pi_num
    R = row_basis(F)
    print(f"R: 27 exact rows spanning row space of I-Π (denominator {den})")
    P211, _p_den = p211_int()

    sites = [int(os.environ["CUT"])] if "CUT" in os.environ else [0, 1, 2, 3]
    reports = []
    for a in sites:
        print(f"== cut {a}|rest ==")
        reports.append(cut_E1(a, Pi_num, den, R, P211))

    ok = all(c["M_kernel_zero"] for rep in reports for c in rep["charts"])
    print(f"\nE1 (1|3 cuts, generic strata, all charts): "
          f"{'PROVED' if ok else 'FAILED'}")
    out = os.path.join(os.path.dirname(__file__), "sigma_E1_symbolic_report.json")
    with open(out, "w") as f:
        json.dump({"reports": reports, "all_zero": bool(ok),
                   "elapsed_sec": time.time() - t0}, f, indent=2)
    print(f"report -> {out}  ({time.time() - t0:.1f}s)")


if __name__ == "__main__":
    main()
