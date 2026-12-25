#!/usr/bin/env python3
r"""sigma_exact_counterexample.py — step (E2): an exact rational μ in the
3-cut PPT slice of the rational generic V, with w211(μ) > 0, certified by
integer arithmetic only.

Pipeline
--------
1.  Exact rational idempotent Π (profile (1,2,1,1), dim V = 54) built from
    Young idempotents conjugated by g = (1 + U_σ/2)(1 + U_τ/3) with
    σ = (0123), τ = (012); the inverses are closed-form geometric series
    (U_σ⁴ = 1, U_τ³ = 1), so every entry of Π is a rational with a small
    denominator.  Π² = Π is verified exactly; rank Π = Tr Π = 54.
2.  Exact affine slice {c ∈ R²⁴ : (I−Π) μ(c) = 0, Tr μ(c) = 1} where
    μ(c) = Σ c_k B_k runs over the Hermitian permutation basis.  The range
    condition is encoded by the exact integer Gram matrix
    G_kl = Re⟨(I−Π)B_k, (I−Π)B_l⟩ (G c = 0 ⟺ Σ c_k (I−Π)B_k = 0 since G is
    a PSD Gram); the system [G; t] c = [0; 1] is solved over Q with sympy,
    giving c = c₀ + S y.  By compression confinement the y-space is small
    (⊕ Herm(L_λ) = 7 real dims + one gauge direction).
3.  Numeric SDP over y: maximise w211(μ) subject to the strict LMIs
    B_q† μ B_q ⪰ t₀ I (compressed positivity on V) and μ^{T_X} ⪰ t₀ I for
    X in the cut set.
4.  Round y to the 2^{-L} grid, rebuild the exact rational μ_r, and verify
    with integer arithmetic only (no floating point in the checks):
      (a) G c_r = 0 exactly            → range μ_r ⊆ V,
      (b) Tr μ_r = 1 exactly,
      (c) B_q† μ_r B_q ≻ 0 via Bareiss → μ_r ⪰ 0 with rank 54,
      (d) μ_r^{T_X} ≻ 0 via Bareiss for each cut → strict PPT,
      (e) w211(μ_r) = Tr(P_[2,1,1] μ_r) is an explicit positive rational.
    Bareiss fraction-free elimination produces the leading principal
    minors as exact integers; all positive ⟺ positive definite (Sylvester).

Together with (E1) on the same V (products in V have zero [2,1,1]
component; numerically max 8×10⁻¹⁸ per cut, symbolic proof in progress)
this certifies μ_r ∈ PPPT_σ \ BISEP_σ exactly.

Usage::

    python3 -m tools.numerics.sigma_exact_counterexample            # 3-cut
    CUTS=full python3 -m tools.numerics.sigma_exact_counterexample  # 7 cuts
"""
from __future__ import annotations

import itertools
import json
import os
import time
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple

import numpy as np

try:
    import cvxpy as cp
except Exception:                       # pragma: no cover
    cp = None

from tools.sigma_extension import sigma_param as sp

HD = sp.HILB_DIM                       # 81
S4 = list(itertools.permutations(range(4)))
CUTS_3 = ("12", "1", "13")
CUTS_FULL = ("12", "13", "14", "1", "2", "3", "4")


# ----------------------------------------------------------------------
# exact permutation matrices and index maps
# ----------------------------------------------------------------------

def perm_index_map(sigma: Sequence[int]) -> np.ndarray:
    """pi with U_σ e_j = e_{pi[j]} (column index map of the 0/1 matrix)."""
    U = sp._perm_matrix(tuple(sigma))
    return np.argmax(U, axis=0)


def perm_matrix_int(sigma: Sequence[int]) -> np.ndarray:
    """U_σ as an object-int 81×81 matrix."""
    return sp._perm_matrix(tuple(sigma)).astype(np.int64).astype(object)


def frac_mat(Mint: np.ndarray, den: int) -> np.ndarray:
    return np.vectorize(lambda a: Fraction(int(a), den), otypes=[object])(Mint)


# ----------------------------------------------------------------------
# 1. exact rational Π  (simple-inverse g)
# ----------------------------------------------------------------------

def exact_pi(three_factor: bool = False,
             third_spec: str = "") -> Tuple[np.ndarray, int]:
    """Return (Pi_num, DEN) with Π = Pi_num / DEN, verified idempotent.

    third_spec: alternative third factor "p0p1p2p3:num/den"
    (e.g. "0231:1/2" for (1 + U_{(123)}/2), the sigma_margin_scan winner);
    overrides three_factor.  The inverse is the closed-form geometric
    series (1 + cU)^{-1} = (Σ_{j<k} (−c)^j U^j)/(1 − (−c)^k), k = ord(U).
    """
    def sgn(p):
        s, seen = 1, set()
        for a in range(4):
            if a in seen:
                continue
            l, j = 0, a
            while j not in seen:
                seen.add(j); j = p[j]; l += 1
            s *= (-1) ** (l - 1)
        return s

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

    U = {p: perm_matrix_int(p) for p in S4}
    I = np.eye(HD, dtype=np.int64).astype(object)
    CHI = {"y4": {(): 1, (2,): 1, (2, 2): 1, (3,): 1, (4,): 1},
           "y31": {(): 3, (2,): 1, (2, 2): -1, (3,): 0, (4,): -1},
           "y22": {(): 2, (2,): 0, (2, 2): 2, (3,): -1, (4,): 0},
           "y211": {(): 3, (2,): -1, (2, 2): -1, (3,): 0, (4,): 1}}
    F = {"y4": 1, "y31": 3, "y22": 2, "y211": 3}
    z = {}
    for lam in CHI:
        acc = np.zeros((HD, HD), dtype=object)
        for p in S4:
            ch = CHI[lam][cyclen(p)]
            if ch:
                acc = acc + ch * U[p]
        z[lam] = frac_mat(acc * F[lam], 24)

    def sym_on(sites, signed=False):
        acc = np.zeros((HD, HD), dtype=object)
        for q in itertools.permutations(sites):
            m = list(range(4))
            for s_, t_ in zip(sites, q):
                m[s_] = t_
            p = tuple(m)
            acc = acc + (sgn(p) if signed else 1) * U[p]
        return acc

    E31 = frac_mat(sym_on((0, 1, 2)) @ sym_on((0, 3), signed=True) * 3, 24)
    E22 = frac_mat((sym_on((0, 1)) @ sym_on((2, 3)))
                   @ (sym_on((0, 2), signed=True)
                      @ sym_on((1, 3), signed=True)) * 2, 24)
    E211 = frac_mat(sym_on((0, 1)) @ sym_on((0, 2, 3), signed=True) * 3, 24)

    u4 = frac_mat(U[(1, 2, 3, 0)], 1)     # σ = 4-cycle: i -> i+1
    u3 = frac_mat(U[(1, 2, 0, 3)], 1)     # τ = 3-cycle on sites 0,1,2
    u4b = frac_mat(U[(3, 0, 1, 2)], 1)    # σ' = 4-cycle: i -> i-1
    If = frac_mat(I, 1)
    half, third = Fraction(1, 2), Fraction(1, 3)
    g1 = If + half * u4
    g1i = Fraction(16, 15) * (If - half * u4 + Fraction(1, 4) * (u4 @ u4)
                              - Fraction(1, 8) * (u4 @ u4 @ u4))
    g2 = If + third * u3
    g2i = Fraction(27, 28) * (If - third * u3 + Fraction(1, 9) * (u3 @ u3))
    g = g1 @ g2
    gi = g2i @ g1i
    if third_spec:
        # generic third factor (1 + c U_p), closed-form geometric inverse
        pstr, cstr = third_spec.split(":")
        p = tuple(int(ch) for ch in pstr)
        c = Fraction(cstr)
        up = frac_mat(U[p], 1)
        k, q = 1, p
        while q != (0, 1, 2, 3):
            q = tuple(q[i] for i in p); k += 1
        acc, pw = If * Fraction(0), If
        for j in range(k):
            acc = acc + (-c) ** j * pw
            pw = pw @ up
        g3 = If + c * up
        g3i = (Fraction(1) / (1 - (-c) ** k)) * acc
        assert np.all(g3 @ g3i == If), "third factor inverse failed"
        g = g @ g3
        gi = g3i @ gi
    elif three_factor:
        # third factor (1 + U_{σ'}/5) with σ' a 4-cycle (U_{σ'}^4 = I):
        # inverse = (625/624)(1 - U/5 + U²/25 - U³/125).  Gives a V with a
        # strictly positive full-PPT margin (unlike the 2-factor V).
        fifth = Fraction(1, 5)
        g3 = If + fifth * u4b
        g3i = Fraction(625, 624) * (If - fifth * u4b + Fraction(1, 25) * (u4b @ u4b)
                                    - Fraction(1, 125) * (u4b @ u4b @ u4b))
        g = g @ g3
        gi = g3i @ gi

    Pi = (z["y4"] + z["y31"] - g @ (E31 @ gi)
          + g @ (E22 @ gi) + g @ (E211 @ gi))
    # exact idempotency and trace
    assert np.all(Pi @ Pi == Pi), "Pi not exactly idempotent"
    tr = sum(Pi[i, i] for i in range(HD))
    assert tr == 54, f"trace {tr} != 54"
    # clear denominators
    den = 1
    for a in Pi.flat:
        den = den * a.denominator // __import__("math").gcd(den, a.denominator)
    Pi_num = np.vectorize(lambda a: int(a * den), otypes=[object])(Pi)
    return Pi_num, den


# ----------------------------------------------------------------------
# 2. exact affine slice
# ----------------------------------------------------------------------

def herm_basis_exact() -> List[Dict[str, object]]:
    """Basis B_k = num_re/2 + i num_im/2 as integer column-permutation data."""
    _, labels = sp.herm_basis()
    out = []
    for kind, sigma in labels:
        pi1 = perm_index_map(sigma)
        pi2 = perm_index_map(sp.inverse_perm(sigma))
        out.append({"kind": kind, "sigma": sigma, "pi": pi1, "pi_inv": pi2})
    return out


def slice_gram(Pi_num: np.ndarray, den: int,
               basis: List[Dict[str, object]]) -> np.ndarray:
    """Integer Gram G_kl = Re<(I-Π)B_k, (I-Π)B_l> * (2den)²  (24×24)."""
    F = np.eye(HD, dtype=np.int64).astype(object) * den - Pi_num  # (I-Π)*den
    rows_re, rows_im = [], []
    for b in basis:
        C1 = F[:, b["pi"]]        # F @ U_σ
        C2 = F[:, b["pi_inv"]]    # F @ U_{σ^{-1}}
        if b["kind"] == "self":
            rows_re.append((2 * C1).reshape(-1))
            rows_im.append(np.zeros(HD * HD, dtype=object))
        elif b["kind"] == "pair_re":
            rows_re.append((C1 + C2).reshape(-1))
            rows_im.append(np.zeros(HD * HD, dtype=object))
        else:                     # pair_im: i(U - U^{-1})/2
            rows_re.append(np.zeros(HD * HD, dtype=object))
            rows_im.append((C1 - C2).reshape(-1))
    X = np.array([np.concatenate([r, i])
                  for r, i in zip(rows_re, rows_im)], dtype=object)
    return X @ X.T


def exact_slice(Pi_num: np.ndarray, den: int,
                basis: List[Dict[str, object]]):
    """Solve {G c = 0, t·c = 1} over Q.  Returns (c0, S) as Fraction arrays."""
    import sympy
    G = slice_gram(Pi_num, den, basis)
    # trace row: Tr B_k ; self: Tr U_σ ; pair_re: (Tr U + Tr U^{-1})/2 ; im: 0
    t_row = []
    for b in basis:
        if b["kind"] == "self":
            t_row.append(Fraction(int(np.sum(b["pi"] == np.arange(HD)))))
        elif b["kind"] == "pair_re":
            t1 = int(np.sum(b["pi"] == np.arange(HD)))
            t2 = int(np.sum(b["pi_inv"] == np.arange(HD)))
            t_row.append(Fraction(t1 + t2, 2))
        else:
            t_row.append(Fraction(0))
    K = len(basis)
    M = sympy.Matrix([[sympy.Rational(int(G[i, j])) for j in range(K)]
                      for i in range(K)]
                     + [[sympy.Rational(t.numerator, t.denominator)
                         for t in t_row]])
    rhs = sympy.Matrix([0] * K + [1])
    sol, params = M.gauss_jordan_solve(rhs)
    c0 = np.array([Fraction(int(x.p), int(x.q)) if x.is_Rational else None
                   for x in sol.subs({p: 0 for p in params})],
                  dtype=object)
    S_cols = []
    for p in params:
        col = sol.applyfunc(lambda e: e.diff(p))
        S_cols.append([Fraction(int(x.p), int(x.q)) for x in col])
    S = np.array(S_cols, dtype=object).T if S_cols else np.zeros((K, 0), object)
    return c0, S


# ----------------------------------------------------------------------
# exact μ(c), PT, Bareiss
# ----------------------------------------------------------------------

def mu_exact(c: np.ndarray, basis: List[Dict[str, object]]):
    """μ = Σ c_k B_k as (Re, Im) Fraction matrices."""
    re = np.zeros((HD, HD), dtype=object); re[:] = Fraction(0)
    im = np.zeros((HD, HD), dtype=object); im[:] = Fraction(0)
    idx = np.arange(HD)
    for ck, b in zip(c, basis):
        if ck == 0:
            continue
        if b["kind"] == "self":
            re[b["pi"], idx] += ck
        elif b["kind"] == "pair_re":
            re[b["pi"], idx] += ck / 2
            re[b["pi_inv"], idx] += ck / 2
        else:                     # i(U - U^{-1})/2
            im[b["pi"], idx] += ck / 2
            im[b["pi_inv"], idx] += -ck / 2
    return re, im


def pt_pair(re: np.ndarray, im: np.ndarray, cut: str):
    return (sp.partial_transpose(re, cut), sp.partial_transpose(im, cut))


def to_int_pair(re: np.ndarray, im: np.ndarray):
    """Clear denominators jointly; return (Re_int, Im_int)."""
    from math import gcd
    den = 1
    for a in itertools.chain(re.flat, im.flat):
        den = den * a.denominator // gcd(den, a.denominator)
    f = np.vectorize(lambda a: int(a * den), otypes=[object])
    return f(re), f(im), den


def real_embed(re_i: np.ndarray, im_i: np.ndarray) -> np.ndarray:
    return np.block([[re_i, -im_i], [im_i, re_i]])


def bareiss_pd(M: np.ndarray) -> Tuple[bool, int]:
    """Exact PD test for a symmetric object-int matrix (Sylvester+Bareiss)."""
    A = M.copy()
    n = A.shape[0]
    prev = 1
    for k in range(n):
        piv = A[k, k]
        if piv <= 0:
            return False, k
        if k < n - 1:
            sub = A[k + 1:, k + 1:]
            col = A[k + 1:, k:k + 1]
            row = A[k:k + 1, k + 1:]
            A[k + 1:, k + 1:] = (sub * piv - col @ row) // prev
        prev = piv
    return True, -1


def p211_trace(re: np.ndarray, basis_unused=None) -> Fraction:
    """Tr(P_[2,1,1] μ) for exact μ (uses Re part only; result is real)."""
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

    total = Fraction(0)
    for p in S4:
        ch = CHI211[cyclen(p)]
        if ch == 0:
            continue
        pi = perm_index_map(p)
        # Tr(U_σ μ) = Σ_k μ[k, pi[k]]
        s = sum(re[k, pi[k]] for k in range(HD))
        total += ch * s
    return Fraction(3, 24) * total


# ----------------------------------------------------------------------
# 3-4. SDP + rounding + verification
# ----------------------------------------------------------------------

def main() -> None:
    t0_all = time.time()
    cuts = CUTS_FULL if os.environ.get("CUTS", "") == "full" else CUTS_3
    t0 = float(os.environ.get("T0", "1e-3" if cuts == CUTS_3 else "1e-6"))
    L = int(os.environ.get("ROUND_BITS", "24"))

    print("== exact Π ==")
    three_factor = os.environ.get("THREE_FACTOR", "") == "1"
    third_spec = os.environ.get("THIRD_SPEC", "")
    Pi_num, den = exact_pi(three_factor=three_factor, third_spec=third_spec)
    print(f"Π exact idempotent, trace 54, common denominator {den}"
          f"{' [3-factor g]' if three_factor else ''}"
          f"{f' [third factor {third_spec}]' if third_spec else ''}")

    basis = herm_basis_exact()
    print("== exact slice ==")
    c0, S = exact_slice(Pi_num, den, basis)
    m = S.shape[1]
    print(f"slice parametrised: c = c0 + S y,  dim y = {m}")

    # numeric copies
    Bmats, _ = sp.herm_basis()
    c0f = np.array([float(x) for x in c0])
    Sf = np.array([[float(x) for x in row] for row in S])

    # numeric orthonormal basis of V and 54 exact pivot columns
    Pif = np.vectorize(float)(Pi_num) / den
    u, s, _ = np.linalg.svd(Pif)
    Vb = u[:, s > 0.5]
    # pivot columns via greedy column selection (scipy-free)
    cols, R = [], Pif.copy()
    for _ in range(54):
        norms = np.linalg.norm(R, axis=0)
        j = int(np.argmax(norms))
        cols.append(j)
        q = R[:, j] / norms[j]
        R = R - np.outer(q, q @ R)
    cols = sorted(cols)

    print("== SDP ==")
    if cp is None:
        raise RuntimeError("cvxpy required")
    y = cp.Variable(m)
    cvec = c0f + Sf @ y

    def herm_of(mat_list, coeff):
        acc = 0
        for M, ck in zip(mat_list, coeff):
            acc = acc + ck * M
        return acc

    mu_expr = herm_of(Bmats, cvec)
    comp = cp.real(Vb.conj().T @ mu_expr @ Vb)
    compI = cp.imag(Vb.conj().T @ mu_expr @ Vb)
    comp_embed = cp.bmat([[comp, -compI], [compI, comp]])
    P211f = sp._build_young_projectors()["y211"]
    obj_vec = np.array([float(np.real(np.trace(P211f @ B))) for B in Bmats])
    mode = os.environ.get("MODE", "maxw")
    if mode == "cheb":
        # maximise the PSD margin t subject to w211 ≥ delta
        delta = float(os.environ.get("W211_MIN", "2e-5"))
        tvar = cp.Variable()
        cons = [comp_embed >> tvar * np.eye(108),
                obj_vec @ cvec >= delta]
        for X in cuts:
            ptB = [sp.partial_transpose(B, X) for B in Bmats]
            pt_expr = herm_of(ptB, cvec)
            ptr, pti = cp.real(pt_expr), cp.imag(pt_expr)
            cons.append(cp.bmat([[ptr, -pti], [pti, ptr]])
                        >> tvar * np.eye(162))
        prob = cp.Problem(cp.Maximize(tvar), cons)
        prob.solve(solver=cp.CLARABEL)
        print(f"cheb SDP (w211 ≥ {delta}): status={prob.status}  "
              f"margin t = {prob.value}")
        if prob.status not in ("optimal", "optimal_inaccurate") \
                or prob.value is None or prob.value <= 0:
            raise RuntimeError("cheb SDP failed — lower W211_MIN")
    else:
        cons = [comp_embed >> t0 * np.eye(108)]
        for X in cuts:
            ptB = [sp.partial_transpose(B, X) for B in Bmats]
            pt_expr = herm_of(ptB, cvec)
            ptr, pti = cp.real(pt_expr), cp.imag(pt_expr)
            cons.append(cp.bmat([[ptr, -pti], [pti, ptr]]) >> t0 * np.eye(162))
        prob = cp.Problem(cp.Maximize(obj_vec @ cvec), cons)
        prob.solve(solver=cp.CLARABEL)
        print(f"strict SDP (t0={t0}): status={prob.status}  w211={prob.value}")
        if prob.status not in ("optimal", "optimal_inaccurate"):
            raise RuntimeError("strict SDP infeasible — lower T0")

    print("== rounding & exact verification ==")
    round_mode = os.environ.get("ROUND_MODE", "pow2")
    if round_mode == "common":
        # Minimal-denominator representative: round the (Chebyshev-centre) SDP
        # solution to the smallest common denominator D that keeps a strict
        # numeric PPT margin; the exact Bareiss checks below then certify it.
        def _num_min_eig(cf):
            mu = sum(ck * B for ck, B in zip(cf, Bmats))
            mu = (mu + mu.conj().T) / 2
            comp = Vb.conj().T @ mu @ Vb
            mins = [np.linalg.eigvalsh((comp + comp.conj().T) / 2).min()]
            for Xc in cuts:
                pt = sp.partial_transpose(mu, Xc); pt = (pt + pt.conj().T) / 2
                mins.append(np.linalg.eigvalsh(pt).min())
            return min(mins)
        cand = [int(x) for x in os.environ.get(
            "ROUND_DENS", "512,768,1024,1536,2048,3072,4096,6144,8192,"
            "12288,16384,32768,65536").split(",")]
        chosen = None
        for D in cand:
            y_try = np.array([Fraction(int(round(v * D)), D) for v in y.value],
                             dtype=object)
            if _num_min_eig(np.array([float(x) for x in c0 + S @ y_try])) > 1e-6:
                chosen = (D, y_try); break
        if chosen is None:
            raise RuntimeError("no common-denominator point kept PPT margin — "
                               "widen ROUND_DENS")
        L, y_r = chosen
        print(f"common-denominator rounding: D = {L}")
    else:
        y_r = np.array([Fraction(int(round(v * 2 ** L)), 2 ** L)
                        for v in y.value], dtype=object)
    c_r = c0 + S @ y_r
    mu_re, mu_im = mu_exact(c_r, basis)

    # (a) range: G c_r = 0 exactly (recheck via Σ c_k (I-Π)B_k = 0)
    F = np.eye(HD, dtype=np.int64).astype(object) * den - Pi_num
    acc_re = np.zeros((HD, HD), dtype=object); acc_re[:] = Fraction(0)
    acc_im = np.zeros((HD, HD), dtype=object); acc_im[:] = Fraction(0)
    idx = np.arange(HD)
    FU = {}
    for b in basis:
        for key in ("pi", "pi_inv"):
            tp = tuple(b[key])
            if tp not in FU:
                FU[tp] = F[:, list(tp)]
    for ck, b in zip(c_r, basis):
        if ck == 0:
            continue
        C1, C2 = FU[tuple(b["pi"])], FU[tuple(b["pi_inv"])]
        if b["kind"] == "self":
            acc_re = acc_re + ck * C1
        elif b["kind"] == "pair_re":
            acc_re = acc_re + (ck / 2) * (C1 + C2)
        else:
            acc_im = acc_im + (ck / 2) * (C1 - C2)
    range_ok = bool(np.all(acc_re == 0) and np.all(acc_im == 0))
    print(f"(a) (I-Π)μ_r = 0 exactly: {range_ok}")

    # (b) trace
    tr = sum(mu_re[i, i] for i in range(HD))
    print(f"(b) Tr μ_r = {tr} (== 1: {tr == 1})")

    # (c) compressed PD via Bareiss
    Bq = Pi_num[:, cols]                      # exact integer basis of V
    Cre = Bq.T @ mu_re @ Bq
    Cim = Bq.T @ mu_im @ Bq
    ri, ii, _ = to_int_pair(Cre, Cim)
    ok_c, piv_c = bareiss_pd(real_embed(ri, ii))
    print(f"(c) B_q† μ_r B_q ≻ 0 (Bareiss): {ok_c}")
    gram_ok, _ = bareiss_pd(Bq.T @ Bq)
    print(f"    rank B_q = 54 (Gram PD): {gram_ok}")

    # (d) PT PD via Bareiss
    pt_ok = {}
    for X in cuts:
        pre, pim = pt_pair(mu_re, mu_im, X)
        ri, ii, _ = to_int_pair(pre, pim)
        ok, piv = bareiss_pd(real_embed(ri, ii))
        pt_ok[X] = ok
        print(f"(d) μ_r^T_{X} ≻ 0 (Bareiss): {ok}")

    # (e) w211 exact
    w211 = p211_trace(mu_re)
    print(f"(e) w211(μ_r) = {w211} = {float(w211):.6e} (> 0: {w211 > 0})")

    all_ok = (range_ok and tr == 1 and ok_c and gram_ok
              and all(pt_ok.values()) and w211 > 0)
    print(f"\nEXACT CERTIFICATE {'VALID' if all_ok else 'FAILED'}")

    cert = {"cuts": list(cuts), "t0": t0, "round_bits": L,
            "round_mode": round_mode,
            "third_spec": third_spec or ("u4b:1/5" if three_factor else ""),
            "pi_denominator": den, "pivot_columns": cols,
            "c_r": [str(x) for x in c_r],
            "w211": str(w211), "w211_float": float(w211),
            "checks": {"range_exact": range_ok, "trace_one": bool(tr == 1),
                       "compressed_pd": ok_c, "basis_rank54": gram_ok,
                       "pt_pd": {k: bool(v) for k, v in pt_ok.items()},
                       "w211_positive": bool(w211 > 0)},
            "sdp": {"status": prob.status, "w211_opt": float(prob.value)},
            "elapsed_sec": time.time() - t0_all}
    tag = "full" if cuts == CUTS_FULL else "3cut"
    if third_spec:
        tag += "_tf" + third_spec.replace(":", "_").replace("/", "o")
    elif three_factor:
        tag += "_3factor"
    out = os.path.join(os.path.dirname(__file__),
                       f"sigma_exact_counterexample_{tag}.json")
    with open(out, "w") as f:
        json.dump(cert, f, indent=2)
    print(f"certificate -> {out}   ({cert['elapsed_sec']:.1f}s)")


if __name__ == "__main__":
    main()
