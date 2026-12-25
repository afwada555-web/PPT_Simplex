#!/usr/bin/env python3
r"""sigma_E1_2cut.py — step (E1) for the three 2|2 cuts: every admissible
product across a 2|2 bipartition that lies in the rational V has zero
[2,1,1]-component.  Completes E1 (with sigma_E1_torus.py for the 1|3 cuts).

Setting.  For a 2|2 cut A|B (A, B two sites each) a product vector is
w = ψ ⊗_A φ with ψ, φ ∈ C³⊗C³.  Viewing ψ as a 3×3 matrix, membership
w ∈ V = range(Π) reads N(ψ)φ = 0 where N(ψ) is an 81×9 matrix, linear in
the 9 entries of ψ.  The [2,1,1]-part is M(ψ)φ = P_[2,1,1](ψ⊗φ).  The claim

    (E1-2|2)   ker N(ψ) ⊆ ker M(ψ)   for every ψ ∈ C³⊗C³,

says every admissible 2|2 product has P_[2,1,1] w = 0 (note ⟨w|P|w⟩ = 0 with
P a projector forces P w = 0).  Equivalently rank[N(ψ); M(ψ)] = rank N(ψ).

Method (GL(3,C) congruence).  Π ∈ C[S_4] commutes with A^{⊗4} for every
A ∈ GL(3,C) (Schur–Weyl), so both N and M are A^{⊗4}-covariant:
N((A⊗A)ψ)((A⊗A)φ) = A^{⊗4} N(ψ)φ and likewise for M.  Hence (E1-2|2) is
invariant under the congruence ψ ↦ AψAᵀ.  It therefore suffices to verify
it on a COMPLETE set of congruence representatives of 3×3 matrices, obtained
by splitting M = S + K into symmetric part S and antisymmetric part K:

  * K = 0 (M symmetric).  Complex symmetric bilinear forms are classified by
    rank, so M ~ I₃, diag(1,1,0), diag(1,0,0)=v⊗v, or 0.  (Finite, exact.)

  * K ≠ 0.  A 3×3 antisymmetric matrix has even rank, so rank K = 2, and all
    rank-2 antisymmetric forms are congruent to J₀ = e₀∧e₁; hence M ~ S+J₀
    with S symmetric.  Reduce S by the stabiliser
    Stab(J₀) = {A : A J₀ Aᵀ = J₀} = SL₂(top block) ⋉ shears × scaling:
      Case A  (S₂₂ ≠ 0): the shear A = I + v e₂ᵀ (v=(v₀,v₁,0)) kills S₀₂,S₁₂;
              scale S₂₂ → 1; SL₂ reduces the top 2×2 block B₂ by rank+det →
              M(δ,1)=[[1,1,0],[-1,δ,0],[0,0,1]] (B₂ rank 2),
              A2=[[1,1,0],[-1,0,0],[0,0,1]] (rank 1),
              A3=[[0,1,0],[-1,0,0],[0,0,1]] (rank 0).
      Case B0 (S₂₂ = 0, (S₀₂,S₁₂) = 0):  M(δ,0)=[[1,1,0],[-1,δ,0],[0,0,0]]
              (B₂ rank 2), [[1,1,0],[-1,0,0],[0,0,0]], [[0,1,0],[-1,0,0],[0,0,0]].
      Case B1 (S₂₂ = 0, (S₀₂,S₁₂) ≠ 0):  SL₂ sends (S₀₂,S₁₂) → (1,0), giving
              the 3-parameter family M(x,y,z) = [[x,y+1,1],[y-1,z,0],[1,0,0]].
    Every symmetric S falls in exactly one of A/B0/B1, so the list is
    complete.  (Key fact for Cases A/B: for nonsingular 3×3 M,
    det(Φ − I) = det(M⁻ᵀ)·det(M − Mᵀ) = 0 since M − Mᵀ is odd-size
    antisymmetric, so the cosquare Φ=M⁻ᵀM always has eigenvalue 1.)

B1 note.  The 3-parameter B1 family is reduced to two explicit
representatives M(0,0,1), M(0,0,0) by the residual-symmetry argument in
sigma_E1_2cut_B1_reduce.py (Stab(J_0) acts on (x,y,z) with a single orbit
on each of {z≠0} and {z=0}); rank N = 9 at both reps ⇒ rank N = 9 on all
of B1.  That is the paper-surveyable certificate.  The Gröbner /
residual-point argument below is kept as an independent numeric
cross-check.

Verification.  For representatives with ker N = 0 the inclusion is vacuous.
For the 1-parameter families M(δ,1), M(δ,0) the gcd of several 9×9 minors
is univariate, so its complex roots are exactly the δ with rank N < 9
(Bézout): gcd = const ⟹ no drop anywhere; otherwise every root of every
irreducible factor (rational or algebraic, all_roots) is checked exactly
for the kernel inclusion rank[N; M211] = rank N.  Which family drops is
V-dependent (the 2- and 3-factor g drop only in M(δ,0); the winner V of
sigma_margin_scan also drops in M(δ,1)).  For the 3-parameter B1 family a
constant gcd is NOT sufficient (multivariate gcd only excludes codim-1
common components; e.g. gcd(x,y)=1 yet V(x,y)={0}).  The correct certificate
chain, implemented here, is:
  (a) collect ~24 diverse 9×9 minors and compute their reduced Gröbner
      basis over Q; GB = [1] means no common complex zero (weak
      Nullstellensatz), hence rank N = 9 for ALL (x,y,z);
  (b) otherwise the residual ideal is zero-dimensional in practice: solve
      the lex GB for the finitely many candidate points and compute the
      EXACT rank of N at each (over the relevant number field).  rank 9 at
      a candidate shows it is not a common zero of ALL minors (spurious);
      if all candidates are spurious, V(all minors) = ∅ and rank N = 9
      everywhere.  A genuine drop (rank < 9) would instead be handled like
      the M(δ,0) drops, by checking rank[N; M211] = rank N there.
The only representatives with ker N ≠ 0 are v⊗v (ker 3) and the finitely
many special δ of M(δ,0) (rational roots of its univariate minor gcd); on
each we check rank[N; M211] = rank N exactly.

Usage::

    python3 -m tools.numerics.sigma_E1_2cut
"""
from __future__ import annotations

import itertools
import json
import os
import time
from typing import Dict, List, Tuple

import numpy as np
import sympy as sp

from tools.numerics.sigma_exact_counterexample import exact_pi, HD
from tools.numerics.sigma_E1_symbolic import p211_int

IDX = list(itertools.product(range(3), repeat=4))
FLAT = {t: i for i, t in enumerate(IDX)}
CUTS = {"12|34": ((0, 1), (2, 3)),
        "13|24": ((0, 2), (1, 3)),
        "14|23": ((0, 3), (1, 2))}


def _stacker(F: np.ndarray, P211: np.ndarray, cut, comp):
    phipairs = list(itertools.product(range(3), repeat=2))

    def widx(a, b, c, d):
        full = [0, 0, 0, 0]
        full[cut[0]] = a; full[cut[1]] = b
        full[comp[0]] = c; full[comp[1]] = d
        return FLAT[tuple(full)]

    def build(Ment):
        Nd = [[sp.Integer(0)] * 9 for _ in range(HD)]
        Md = [[sp.Integer(0)] * 9 for _ in range(HD)]
        for j, (c, d) in enumerate(phipairs):
            for (a, b), val in Ment.items():
                if val == 0:
                    continue
                col = widx(a, b, c, d)
                for w in range(HD):
                    fv = int(F[w, col])
                    if fv:
                        Nd[w][j] += fv * val
                    mv = int(P211[w, col])
                    if mv:
                        Md[w][j] += mv * val
        return sp.Matrix(Nd), sp.Matrix(Md)

    return build


def _ent(M):
    return {(a, b): sp.nsimplify(M[a][b]) for a in range(3) for b in range(3)}


def _minor_gcd(N, var, samples):
    """gcd over Q[var] of 9×9 minors picked at several sample points."""
    minors = []
    for xv in samples:
        A = np.array(N.subs({var: sp.Rational(xv)}).tolist(), dtype=float)
        rows, R = [], A.copy()
        for _ in range(9):
            nb = np.linalg.norm(R, axis=1)
            i = int(np.argmax(nb))
            rows.append(i)
            q = R[i] / nb[i]
            R = R - np.outer(R @ q, q)
        dt = N[sorted(rows), :].det()
        if dt != 0:
            minors.append(sp.Poly(dt, var))
    g = minors[0]
    for m in minors[1:]:
        g = sp.gcd(g, m)
    return sp.Poly(g, var)


def _diverse_minors(N, gens, n_target=24, seed=11):
    """Collect up to n_target distinct nonzero 9×9 minors of the pencil N.

    Row sets come from randomised greedy pivoting at random rational points,
    which keeps the minors generically nonsingular and structurally diverse."""
    import random as _random
    _random.seed(seed)
    minors = set()
    for _trial in range(60):
        pt = [sp.Rational(_random.randint(-6, 6), _random.randint(1, 4))
              for _ in gens]
        A = np.array(N.subs(dict(zip(gens, pt))).tolist(), dtype=float)
        if np.linalg.matrix_rank(A, tol=1e-9) < 9:
            continue
        rows, R = [], A.copy()
        for _ in range(9):
            nb = np.linalg.norm(R, axis=1)
            cand = np.argsort(-nb)[:5]
            i = int(cand[_random.randint(0, 4)])
            rows.append(i)
            q = R[i] / max(nb[i], 1e-30)
            R = R - np.outer(R @ q, q)
        if len(set(rows)) < 9:
            continue
        dt = N[sorted(set(rows)), :].det()
        if dt != 0:
            minors.add(sp.expand(dt))
        if len(minors) >= n_target:
            break
    return list(minors)


def _family_delta_certificate(build, tmpl, var, samples):
    """Certify ker N(δ) ⊆ ker M211(δ) for ALL δ in a 1-parameter family.

    The gcd of the 9×9 minors is univariate, so its roots are exactly the
    δ with rank N(δ) < 9 (Bézout; pre:common-zero (i)).  Every complex
    root — rational or algebraic, via all_roots() — is checked exactly:
    rank[N; M211] = rank N there (kernel inclusion at the drop).

    Returns (ok, record)."""
    N, _ = build(_ent(tmpl(var)))
    g = _minor_gcd(N, var, samples)
    rec = {"gcd_degree": int(g.degree()), "drops": [], "all_ok": True}
    if g.degree() == 0:
        return True, rec
    for fac, _mult in sp.factor_list(g.as_expr(), var)[1]:
        pf = sp.Poly(fac, var)
        if pf.degree() == 0:
            continue
        for r in pf.all_roots():
            Nr, Mr = build(_ent(tmpl(r)))
            rN = Nr.rank()
            rT = Nr.col_join(Mr).rank()
            ok = (rN == rT)
            rec["drops"].append({"delta": str(r), "rankN": int(rN),
                                 "rankT": int(rT), "ok": bool(ok)})
            if not ok:
                rec["all_ok"] = False
    return rec["all_ok"], rec


def _b1_no_drop_certificate(N, Mstack, gens):
    """Certify rank N(x,y,z) = 9 for ALL parameter values of the B1 family.

    Chain: (a) Gröbner basis of ~24 diverse minors == [1]  ⇒  no common
    complex zero (weak Nullstellensatz).  (b) Otherwise solve the lex GB
    (zero-dimensional residual) and compute the EXACT rank of N at each
    candidate point over the relevant number field: rank 9 ⇒ the point is
    not a common zero of ALL minors (spurious).  All-spurious ⇒
    V(all minors) = ∅.  A genuine drop (rank < 9) is accepted only if
    rank[N; M211] = rank N there (kernel inclusion).

    Returns (ok, record)."""
    minors = _diverse_minors(N, gens)
    gb = sp.groebner(minors, *gens, order="grevlex")
    if sp.Integer(1) in gb.exprs:
        return True, {"n_minors": len(minors), "groebner_one": True}
    gb_lex = sp.groebner(minors, *gens, order="lex")
    sols = sp.solve(list(gb_lex.exprs), list(gens), dict=True)
    rec = {"n_minors": len(minors), "groebner_one": False,
           "candidates": [], "all_ok": True}
    for s in sols:
        Ns = N.subs(s)
        rN = Ns.rank()
        entry = {"point": {str(k): str(v) for k, v in s.items()},
                 "rankN": int(rN)}
        if rN == 9:
            entry["verdict"] = "spurious"
        else:
            rT = Ns.col_join(Mstack.subs(s)).rank()
            entry["rankT"] = int(rT)
            entry["verdict"] = "drop_ok" if rT == rN else "DROP_FAIL"
            if rT != rN:
                rec["all_ok"] = False
        rec["candidates"].append(entry)
    return rec["all_ok"], rec


# ker N = 0 representatives (Cases A/B0 finite reps).  Case A: A2, A3; Case B0:
# B2rank1 reps; K=0 symmetric: I3, diag(1,1,0).  (The cosquare-degenerate reps
# J2(1)+1, J3(1), J2(-1)+1 are redundant cross-checks, covered by M(δ,1)/B1.)
STATIC_REPS = {
    "I3 (K=0 sym rank3)":       [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    "diag(1,1,0) (K=0 sym r2)": [[1, 0, 0], [0, 1, 0], [0, 0, 0]],
    "A2 (S22!=0, B2 rank1)":    [[1, 1, 0], [-1, 0, 0], [0, 0, 1]],
    "A3 (S22!=0, B2 rank0)":    [[0, 1, 0], [-1, 0, 0], [0, 0, 1]],
    "B0 (S22=0, B2 rank1)":     [[1, 1, 0], [-1, 0, 0], [0, 0, 0]],
    "B0 (S22=0, B2 rank0)":     [[0, 1, 0], [-1, 0, 0], [0, 0, 0]],
    "e0e1^T (nonsym rank1)":    [[0, 1, 0], [0, 0, 0], [0, 0, 0]],
    "J2(1)+1 (redundant)":      [[1, 1, 0], [0, 1, 0], [0, 0, 1]],
    "J3(1) (redundant)":        [[1, 1, 0], [0, 1, 1], [0, 0, 1]],
    "J2(-1)+1 (redundant)":     [[0, 1, 0], [-1, 1, 0], [0, 0, 1]],
}
# reps that DO have ker N != 0 -> verify rank[N;M]=rank N
KERNEL_REPS = {"v⊗v=e0e0^T (K=0 sym rank1)": [[1, 0, 0], [0, 0, 0], [0, 0, 0]]}



def main() -> None:
    t0 = time.time()
    Pi_num, den = exact_pi(three_factor=os.environ.get("THREE_FACTOR", "") == "1",
                           third_spec=os.environ.get("THIRD_SPEC", ""))
    F = np.eye(HD, dtype=np.int64).astype(object) * den - Pi_num
    P211, _pd = p211_int()
    d = sp.symbols("d")
    report = {"cuts": {}}
    all_ok = True

    for cname, (cut, comp) in CUTS.items():
        build = _stacker(F, P211, cut, comp)
        rec = {"static_kerN0": {}, "family_M_delta_1": {}, "drops": []}
        print(f"=== cut {cname} ===")

        # static reps: ker N = 0 (rank N = 9)
        for name, M in STATIC_REPS.items():
            N, _ = build(_ent(M))
            r = N.rank()
            rec["static_kerN0"][name] = r
            ok = (r == 9)
            all_ok = all_ok and ok
            print(f"  {name}: rank N = {r}  {'ker0' if ok else 'HAS KERNEL'}")

        # 1-parameter families: gcd roots = all possible rank drops (Bézout);
        # verify the kernel inclusion rank[N;M]=rank N at every complex root
        samples = [sp.Rational(37, 100), sp.Rational(-7, 10),
                   sp.Rational(13, 5), sp.Rational(1, 3)]
        for key, tmpl in (
                ("family_M_delta_1",
                 lambda dd: [[1, 1, 0], [-1, dd, 0], [0, 0, 1]]),
                ("family_M_delta_0",
                 lambda dd: [[1, 1, 0], [-1, dd, 0], [0, 0, 0]])):
            okf, recf = _family_delta_certificate(build, tmpl, d, samples)
            rec[key] = recf
            all_ok = all_ok and okf
            lbl = "M(d,1)" if key.endswith("_1") else "M(d,0)"
            print(f"  {lbl}: gcd degree {recf['gcd_degree']}; "
                  f"drops {[e['delta'] for e in recf['drops']]}")
            for e in recf["drops"]:
                print(f"    delta={e['delta']}: rankN={e['rankN']} "
                      f"rank[N;M]={e['rankT']}  "
                      f"{'OK' if e['ok'] else 'FAIL'}")

        # Case B1 family M(x,y,z): Nullstellensatz/residual-point certificate
        # (multivariate: a constant minor-gcd would NOT suffice)
        xB, yB, zB = sp.symbols("x y z")
        NB1, MB1 = build(_ent([[xB, yB + 1, 1], [yB - 1, zB, 0], [1, 0, 0]]))
        ok, recB1 = _b1_no_drop_certificate(NB1, MB1, (xB, yB, zB))
        rec["family_B1"] = recB1
        all_ok = all_ok and ok
        if recB1.get("groebner_one"):
            print(f"  M(x,y,z) [B1]: GB({recB1['n_minors']} minors) = [1] — "
                  f"no common zero, rank 9 everywhere")
        else:
            verdicts = [c["verdict"] for c in recB1["candidates"]]
            print(f"  M(x,y,z) [B1]: GB != [1]; residual points "
                  f"{len(verdicts)}: {verdicts}  "
                  f"{'OK' if ok else 'FAIL'}")

        # kernel reps (v⊗v): verify rank[N;M]=rank N
        for name, M in KERNEL_REPS.items():
            N, Mm = build(_ent(M))
            rN = N.rank()
            rT = N.col_join(Mm).rank()
            ok = (rN == rT)
            all_ok = all_ok and ok
            rec["drops"].append({"rep": name, "rankN": rN, "rankT": rT,
                                 "ok": ok})
            print(f"  {name}: rankN={rN} rank[N;M]={rT}  {'OK' if ok else 'FAIL'}")

        report["cuts"][cname] = rec

    report["all_ok"] = bool(all_ok)
    report["elapsed_sec"] = time.time() - t0
    print(f"\nE1 (2|2 cuts, ker N ⊆ ker M_211 for all ψ): "
          f"{'PROVED' if all_ok else 'FAILED'}")
    ts = os.environ.get("THIRD_SPEC", "")
    suffix = ("_tf" + ts.replace(":", "_").replace("/", "o")) if ts \
        else ("_3factor" if os.environ.get("THREE_FACTOR", "") == "1" else "")
    out = os.path.join(os.path.dirname(__file__),
                       f"sigma_E1_2cut_report{suffix}.json")
    with open(out, "w") as f:
        json.dump(report, f, indent=2)
    print(f"report -> {out}  ({report['elapsed_sec']:.1f}s)")


if __name__ == "__main__":
    main()
