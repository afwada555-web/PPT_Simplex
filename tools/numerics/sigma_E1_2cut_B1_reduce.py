#!/usr/bin/env python3
r"""sigma_E1_2cut_B1_reduce.py — paper-surveyable certificate for the B1
stratum of the E1-2|2 kernel inclusion.

The B1 stratum of the GL(3)-congruence classification is
    ψ = M(x,y,z) = S(x,y,z) + J_0,
    S(x,y,z) = [[x, y, 1], [y, z, 0], [1, 0, 0]],  J_0 = e_0∧e_1,
i.e. antisymmetric part K = J_0 (rank 2), symmetric part with
S_{02}=1, S_{12}=S_{22}=0 and free (x,y,z) = (S_{00},S_{01},S_{11}).
The old certificate proved rank N(x,y,z) = 9 for all (x,y,z) by a
multivariate Gröbner / residual-point argument.  This replaces it by a
finite reduction, so the B1 case collapses to two explicit matrices.

Reduction lemma (residual symmetry).  Stab(J_0) = {[[P,q],[0,s]] :
P∈SL(2), q∈C², s∈C*} acts on ψ by congruence ψ↦AψA^T, preserving J_0.
The subgroup preserving the normalization (S_{02},S_{12},S_{22})=(1,0,0)
induces on (x,y,z) the infinitesimal motions spanned by the rows of
    T(x,y,z) = [[2y, z, 0], [2, 0, 0], [0, 1, 0], [-2x, 0, 2z]]
(generators E_{02}, E_{12}, and diag(-1,1,1) of Stab(J_0)).  rank T = 3
for z≠0 and rank T = 2 for z=0.  Each stratum ({z≠0}≅C²×C* and
{z=0}≅C², both irreducible) therefore carries full-dimensional orbits at
every point, so is a single orbit of the connected group.  Hence every B1
form is congruent to exactly one of
    M(0,0,1)  (z≠0):  [[0,1,1],[-1,0,0],[1,0,0]] + diag adjust
    M(0,0,0)  (z=0).
Since N is A^{⊗4}-covariant, rank N is a congruence invariant, so
rank N ≡ rank N(rep) on each stratum.

This script verifies, with exact arithmetic:
  (i)   rank T = 3 (z≠0) and 2 (z=0), symbolically;
  (ii)  explicit A∈Stab(J_0) reducing sample generic forms to the reps;
  (iii) rank N = 9 at M(0,0,1) and M(0,0,0) for every cut and every V
        (base / 3-factor / winner).
rank N = 9 ⇔ ker N = 0 ⇔ no admissible product for B1 ⇒ the kernel
inclusion ker N ⊆ ker M_211 is vacuous on B1.

Usage::

    PYTHONPATH=. python3 -m tools.numerics.sigma_E1_2cut_B1_reduce
"""
from __future__ import annotations

import json
import os

import numpy as np
import sympy as sp

from tools.numerics.sigma_E1_2cut import _stacker, _ent, p211_int, CUTS
from tools.numerics.sigma_exact_counterexample import exact_pi, HD

x, y, z = sp.symbols("x y z")
J0 = sp.Matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 0]])
VARIANTS = [("base", {}), ("3factor", {"three_factor": True}),
            ("winner", {"third_spec": "0231:1/2"})]


def S_of(xx, yy, zz):
    return sp.Matrix([[xx, yy, 1], [yy, zz, 0], [1, 0, 0]])


def M_of(xx, yy, zz):
    return S_of(xx, yy, zz) + J0


def motion_matrix():
    """Symbolic 4x3 motion matrix T(x,y,z) of the normalization-preserving
    subalgebra of stab(J_0) acting on (x,y,z)."""
    E = lambda i, j: sp.Matrix(3, 3, lambda a, b: 1 if (a, b) == (i, j) else 0)
    # slice-preserving generators: E02, E12, diag(-1,1,1)
    gens = [E(0, 2), E(1, 2), -E(0, 0) + E(1, 1) + E(2, 2), E(0, 1)]
    S = S_of(x, y, z)
    rows = []
    for a in gens:
        dS = a * S + S * a.T
        # must keep (02,12,22) = 0 on the slice; record (00,01,11) motion
        assert dS[0, 2] == 0 and dS[1, 2] == 0 and dS[2, 2] == 0, \
            "generator leaves the normalization slice"
        rows.append([dS[0, 0], dS[0, 1], dS[1, 1]])
    return sp.Matrix(rows)


def find_A(M0, M1):
    """Explicit A∈Stab(J_0) with A M0 A^T = M1, or None."""
    p = sp.symbols("p0:4")
    q = sp.symbols("q0:2")
    s = sp.Symbol("s")
    A = sp.Matrix([[p[0], p[1], q[0]], [p[2], p[3], q[1]], [0, 0, s]])
    sol = sp.solve(list(A * M0 * A.T - M1), list(p) + list(q) + [s], dict=True)
    for so in sol:
        As = A.subs(so)
        free = As.free_symbols
        Av = As.subs({f: sp.Integer(2) for f in free})
        if Av.det() != 0 and sp.simplify(Av * J0 * Av.T - J0) == sp.zeros(3) \
                and sp.simplify(Av * M0 * Av.T - M1) == sp.zeros(3):
            return Av
    return None


def rankN(build, M):
    N, _ = build(_ent([[M[i, j] for j in range(3)] for i in range(3)]))
    return int(N.rank())


def main() -> None:
    rep = {}
    T = motion_matrix()
    rep["motion_matrix"] = str(T.tolist())
    rank_gen = T.rank()
    rank_z0 = T.subs(z, 0).rank()
    rep["rankT_generic"] = int(rank_gen)
    rep["rankT_z0"] = int(rank_z0)
    print(f"motion matrix T(x,y,z) =\n{sp.pretty(T)}")
    print(f"rank T (generic, z≠0) = {rank_gen}   rank T (z=0) = {rank_z0}")
    assert rank_gen == 3 and rank_z0 == 2

    print("\n== explicit congruence to the two representatives ==")
    red = {}
    A1 = find_A(M_of(0, 0, 1), M_of(sp.Rational(3, 5), sp.Rational(-2, 7),
                                    sp.Rational(4, 3)))
    A0 = find_A(M_of(0, 0, 0), M_of(sp.Rational(5, 2), sp.Rational(-1, 3), 0))
    red["z_nonzero_reduces"] = A1 is not None
    red["z_zero_reduces"] = A0 is not None
    print(f"  M(0,0,1) ~ generic z≠0 form: {'YES' if A1 is not None else 'NO'}")
    print(f"  M(0,0,0) ~ generic z=0 form: {'YES' if A0 is not None else 'NO'}")
    rep["reductions"] = red

    print("\n== rank N = 9 at the two reps, all cuts × all V ==")
    P211, _ = p211_int()
    ranks = {}
    all9 = True
    for vname, kw in VARIANTS:
        Pi_num, den = exact_pi(**kw)
        F = np.eye(HD, dtype=np.int64).astype(object) * den - Pi_num
        ranks[vname] = {}
        for cname, (cut, comp) in CUTS.items():
            build = _stacker(F, P211, cut, comp)
            r1 = rankN(build, M_of(0, 0, 1))
            r0 = rankN(build, M_of(0, 0, 0))
            ranks[vname][cname] = {"M001": r1, "M000": r0}
            all9 = all9 and r1 == 9 and r0 == 9
            print(f"  {vname:8s} {cname}: rank N(M001)={r1} rank N(M000)={r0}")
    rep["rankN_at_reps"] = ranks
    rep["all_rank9"] = bool(all9)
    ok = (rank_gen == 3 and rank_z0 == 2 and A1 is not None
          and A0 is not None and all9)
    rep["certificate_ok"] = bool(ok)
    print(f"\nB1 paper-surveyable certificate: {'VALID' if ok else 'FAILED'}")
    path = os.path.join(os.path.dirname(__file__),
                        "sigma_E1_2cut_B1_reduce.json")
    with open(path, "w") as f:
        json.dump(rep, f, indent=2)
    print(f"-> {path}")


if __name__ == "__main__":
    main()
