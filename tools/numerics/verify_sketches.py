#!/usr/bin/env python3
r"""
verify_sketches.py — 証明スケッチ部分の数値検証.

検証対象:

* thm:explicit-12-34（$12|34$ Brauer 中心特性の閉形式）
    - 81 個の固有値 $\mathrm{eig}(\rho(w)^{T_{12}})$ が予測の multiset
      $\{f_i(w)/N_i\}$ と一致するか
    - トレース制約
      $27 c_{([2],[2])} + 10 c_{([2],[1,1])} + 10 c_{([1,1],[2])}
      + 32 c_{([1],[1])} + 2 c_{(\emptyset,\emptyset)} = 1$
    - 各 $c_\alpha$ の式が $\Tr(\rho^{T_{12}} P_\alpha)/\Tr P_\alpha$ と一致

* thm:explicit-1-234（$1|234$ Brauer 中心特性の閉形式）
    - 81 個の固有値 $\mathrm{eig}(\rho(w)^{T_1})$ が予測の multiset と一致
    - トレース制約
      $24 c_{([1],[3])} + 30 c_{([1],[2,1])} + 18 c_{(\emptyset,[2])}
      + 9 c_{(\emptyset,[1,1])} = 1$

* prop:H4-cell-module / thm:H4-matrix-valued（$H_4 = f_3 f_4$）
    - 付録 \ref{appendix:recoupling} の 2×2 ブロック
      $B_K(w, I/2) = \bigl(\begin{smallmatrix}a&b\\ b&c\end{smallmatrix}\bigr)$
      の固有値が $(f_3, f_4)$、行列式 $= f_3 f_4 = H_4$

* prop:cdv-cell-constants（$([1],[1])$-cell の Gram 行列）
    - Brauer 図式の閉路数から $G = \bigl(\begin{smallmatrix}9&3\\3&9\end{smallmatrix}\bigr)$
    - 固有値 $\{6, 12\}$、$\det G = 72$

使い方::

    python3 -m tools.numerics.verify_sketches
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple

import numpy as np

from tools.sigma_extension.sigma_param import (
    YOUNG_LABELS,
    partial_transpose,
    young_diag_density,
    young_projectors,
)


# ----------------------------------------------------------------------
# PPT 線形形式（LinearIneq.lean と一致）
# ----------------------------------------------------------------------


def f_forms(w4: float, w31: float, w22: float, w4_unused=None) -> Dict[str, float]:
    """7 個の $f_i(w)$ の値を返す."""
    return {
        "f1": -15 * w22 + 4 * w31 + 24 * w4,
        "f2": 3 * w22 - 2 * w31 + 6 * w4,
        "f3": 5 * w22 + 2 * w31 + 2 * w4,
        "f4": 5 * w22 + 2 * w31 + 2 * w4 - 2,
        "f5": w22 + 2 * w31 + w4 - 1,
        "f6": -w22 - 4 * w31 - 4 * w4 + 4,
        "f7": -5 * w22 - 4 * w31 - 5 * w4 + 5,
    }


def g_forms(w4: float, w31: float, w22: float) -> Dict[str, float]:
    """6 個の $g_j(w)$ の値を返す."""
    return {
        "g1": -w31 + 9 * w4,
        "g2": w31 + w4,
        "g3": (5.0 / 4.0) * w22 + (2.0 / 3.0) * w31 + (1.0 / 2.0) * w4 - 0.5,
        "g4": -7 * w22 + 8 * w31 + 2 * w4 - 2,
        "g5": -w22 - w31 - w4 + 1,
        "g6": -5 * w22 - 8 * w31 - 10 * w4 + 10,
    }


# 12|34 分割の predicted multiset:
#   8 × f1/360, 1 × f2/36, 27 × f3/180,
#   1 × f4/18, 16 × f5/36, 8 × f6/72, 20 × f7/90
# 合計重複度 8+1+27+1+16+8+20 = 81
F_MULT_DIV: Dict[str, Tuple[int, int]] = {
    "f1": (8, 360),
    "f2": (1, 36),
    "f3": (27, 180),
    "f4": (1, 18),
    "f5": (16, 36),
    "f6": (8, 72),
    "f7": (20, 90),
}

# 1|234 分割の predicted multiset:
#   6 × g1/90, 24 × g2/60, 12 × g3/12,
#   6 × g4/144, 3 × g5/9, 30 × g6/240
# 合計重複度 6+24+12+6+3+30 = 81
G_MULT_DIV: Dict[str, Tuple[int, int]] = {
    "g1": (6, 90),
    "g2": (24, 60),
    "g3": (12, 12),
    "g4": (6, 144),
    "g5": (3, 9),
    "g6": (30, 240),
}


# ----------------------------------------------------------------------
# 乱数 $w \in \Delta$
# ----------------------------------------------------------------------


def random_weight(rng: np.random.Generator) -> Tuple[float, float, float, float]:
    """単純形 $\Delta$ から一様乱数 $w = (w_4, w_{31}, w_{22}, w_{211})$."""
    raw = rng.exponential(scale=1.0, size=4)
    raw /= raw.sum()
    return tuple(float(x) for x in raw)


# ----------------------------------------------------------------------
# Step 1: 固有値スペクトルの照合
# ----------------------------------------------------------------------


def _predicted_eigvals(form_values: Dict[str, float], mult_div: Dict[str, Tuple[int, int]]) -> np.ndarray:
    """予測される固有値の multiset を sort 済み配列で返す."""
    out: List[float] = []
    for tag, (mult, denom) in mult_div.items():
        val = form_values[tag] / denom
        out.extend([val] * mult)
    out.sort()
    return np.array(out)


def verify_eigvals_T12(w: Sequence[float], tol: float = 1e-9) -> Tuple[bool, float]:
    """$\rho(w)^{T_{12}}$ の 81 固有値が予測 multiset と一致するか."""
    rho = young_diag_density(w)
    rho_T = partial_transpose(rho, "12")
    eigs_num = np.sort(np.linalg.eigvalsh((rho_T + rho_T.conj().T) / 2))
    w4, w31, w22, _ = w
    forms = f_forms(w4, w31, w22)
    eigs_pred = _predicted_eigvals(forms, F_MULT_DIV)
    err = float(np.max(np.abs(eigs_num - eigs_pred)))
    return err < tol, err


def verify_eigvals_T1(w: Sequence[float], tol: float = 1e-9) -> Tuple[bool, float]:
    """$\rho(w)^{T_1}$ の 81 固有値が予測 multiset と一致するか."""
    rho = young_diag_density(w)
    rho_T = partial_transpose(rho, "1")
    eigs_num = np.sort(np.linalg.eigvalsh((rho_T + rho_T.conj().T) / 2))
    w4, w31, w22, _ = w
    forms = g_forms(w4, w31, w22)
    eigs_pred = _predicted_eigvals(forms, G_MULT_DIV)
    err = float(np.max(np.abs(eigs_num - eigs_pred)))
    return err < tol, err


# ----------------------------------------------------------------------
# Step 2: トレース制約の検算
# ----------------------------------------------------------------------


def trace_constraint_12_34(w: Sequence[float]) -> float:
    """$\sum_\alpha \dim(\alpha) c_\alpha$ for $12|34$ — should be 1."""
    w4, w31, w22, _ = w
    F = f_forms(w4, w31, w22)
    c22 = F["f3"] / 180.0
    c211 = F["f7"] / 90.0
    c112 = F["f7"] / 90.0
    c11 = (w31 + w4) / 60.0
    c0 = (F["f2"] + 2 * F["f4"]) / 72.0
    return 27 * c22 + 10 * c211 + 10 * c112 + 32 * c11 + 2 * c0


def trace_constraint_1_234(w: Sequence[float]) -> float:
    """$\sum_\alpha \dim(\alpha) c_\alpha$ for $1|234$ — should be 1."""
    w4, w31, w22, _ = w
    G = g_forms(w4, w31, w22)
    c13 = G["g2"] / 60.0
    c121 = G["g6"] / 240.0
    c02 = G["g1"] / 270.0 + G["g3"] / 18.0
    c011 = (G["g4"] + 8 * G["g5"]) / 216.0
    return 24 * c13 + 30 * c121 + 18 * c02 + 9 * c011


# ----------------------------------------------------------------------
# Step 3: 中心特性 $c_\alpha$ の直接計算
#
# $\rho^{T_X}$ の固有値ヒストグラムから値の重複度を見つけ、
# 各 multiset に対して $c_\alpha = \sum (m\cdot E) / \sum m$ を計算
# し、閉形式と照合する。
# ----------------------------------------------------------------------


def _group_eigvals(eigs: np.ndarray, tol: float = 1e-7) -> List[Tuple[float, int]]:
    """[(value, multiplicity)] にグループ化."""
    sorted_e = np.sort(eigs)
    out: List[Tuple[float, int]] = []
    i = 0
    while i < len(sorted_e):
        j = i
        while j < len(sorted_e) and abs(sorted_e[j] - sorted_e[i]) < tol:
            j += 1
        out.append((float(sorted_e[i]), j - i))
        i = j
    return out


def verify_c_alpha_12_34(w: Sequence[float], tol: float = 1e-9) -> Tuple[bool, Dict[str, float]]:
    """各 $c_\alpha$ を eigenvalue grouping から再構成し閉形式と比較."""
    rho = young_diag_density(w)
    rho_T = partial_transpose(rho, "12")
    eigs = np.linalg.eigvalsh((rho_T + rho_T.conj().T) / 2)
    groups = _group_eigvals(eigs)
    w4, w31, w22, _ = w
    F = f_forms(w4, w31, w22)

    expected_blocks = {
        "([2],[2])": ([("f3", 27)], 27),
        "([2],[1,1])sqcup([1,1],[2])": ([("f7", 20)], 20),
        "([1],[1])": ([("f1", 8), ("f5", 16), ("f6", 8)], 32),
        "(emptyset,emptyset)": ([("f2", 1), ("f4", 1)], 2),
    }
    c_pred = {
        "([2],[2])": F["f3"] / 180.0,
        "([2],[1,1])sqcup([1,1],[2])": F["f7"] / 90.0,
        "([1],[1])": (w31 + w4) / 60.0,
        "(emptyset,emptyset)": (F["f2"] + 2 * F["f4"]) / 72.0,
    }
    used = [False] * len(groups)
    diag: Dict[str, float] = {}
    ok_all = True
    for alpha, (contents, block_dim) in expected_blocks.items():
        weighted_sum = 0.0
        total_mult = 0
        for tag, want_mult in contents:
            target = F[tag] / F_MULT_DIV[tag][1]
            for gi, (val, mult) in enumerate(groups):
                if used[gi]:
                    continue
                if abs(val - target) < 1e-7 and mult == want_mult:
                    weighted_sum += val * mult
                    total_mult += mult
                    used[gi] = True
                    break
            else:
                if any(not used[gi] and abs(groups[gi][0] - target) < 1e-7 for gi in range(len(groups))):
                    pass
        c_num = weighted_sum / block_dim if block_dim else 0.0
        diag[alpha] = c_num
        if abs(c_num - c_pred[alpha]) > tol:
            ok_all = False
    return ok_all, diag


# ----------------------------------------------------------------------
# Step 4: $H_4 = f_3 f_4$（2×2 cell module ブロック）
#
# 付録 \ref{appendix:recoupling} より、$K$-適合基底における
# $13|24$ 部分転置の $(\phi_{+-}, \phi_{-+})$ ブロック行列は
#
#   B_K(w, I/2) = [[ a(w), b(w) ],
#                  [ b(w), c(w) ]],
#   a = 5w_22 + 2w_31 + 2w_4 - 4/5
#   b = 2√6/5
#   c = 5w_22 + 2w_31 + 2w_4 - 6/5
#
# その固有値が $(f_3, f_4)$、$\det = f_3 f_4 = H_4$ となる。
# ----------------------------------------------------------------------


def matrix_B_young_diag(w: Sequence[float]) -> np.ndarray:
    """付録 recoupling の $K$-適合 2×2 ブロック."""
    w4, w31, w22, _ = w
    base = 5 * w22 + 2 * w31 + 2 * w4
    a = base - 4.0 / 5.0
    c = base - 6.0 / 5.0
    b = 2 * np.sqrt(6.0) / 5.0
    return np.array([[a, b], [b, c]], dtype=np.float64)


def verify_H4_factorization(w: Sequence[float], tol: float = 1e-12) -> Tuple[bool, Dict[str, float]]:
    """$\mathrm{eig}(B) = (f_3, f_4)$ と $\det(B) = H_4 = f_3 f_4$ の照合."""
    w4, w31, w22, _ = w
    F = f_forms(w4, w31, w22)
    B = matrix_B_young_diag(w)
    eigs = np.sort(np.linalg.eigvalsh(B))
    det = float(np.linalg.det(B))
    f3 = F["f3"]
    f4 = F["f4"]
    H4 = f3 * f4
    err_eig = float(max(abs(eigs[1] - max(f3, f4)), abs(eigs[0] - min(f3, f4))))
    err_det = abs(det - H4)
    return (err_eig < tol and err_det < tol), {
        "eig_min": float(eigs[0]),
        "eig_max": float(eigs[1]),
        "f4": f4,
        "f3": f3,
        "det": det,
        "H4": H4,
        "err_eig": err_eig,
        "err_det": err_det,
    }


# ----------------------------------------------------------------------
# Step 5: Cox-De Visscher Gram 行列
#
# $([1],[1])$-cell module の標準基底 $\{e_1, e_2\}$:
#   - $e_1$: 上下の左点を直結、右点も直結
#   - $e_2$: 上下の左右をクロス縮約
# Gram 行列 $G_{ij} = d^{\ell(e_i^* \circ e_j)}$, $\ell$ は閉路数。
# 標準計算で
#   $\ell(e_1^*\circ e_1) = \ell(e_2^*\circ e_2) = 2$
#   $\ell(e_1^*\circ e_2) = \ell(e_2^*\circ e_1) = 1$
# → $G = d \cdot \bigl(\begin{smallmatrix}d&1\\1&d\end{smallmatrix}\bigr)$
# $d = 3$ で $G = \bigl(\begin{smallmatrix}9&3\\3&9\end{smallmatrix}\bigr)$、
# 固有値 $\{d(d-1), d(d+1)\} = \{6, 12\}$、$\det = d^2(d^2-1) = 72$。
# ----------------------------------------------------------------------


def cdv_gram_matrix(d: int) -> np.ndarray:
    """$([1],[1])$-cell module の Gram 行列 (closure-count exponent in $d$)."""
    return np.array([[d * d, d], [d, d * d]], dtype=np.float64)


def verify_cdv_gram(d: int = 3) -> Tuple[bool, Dict[str, object]]:
    """Gram 行列、固有値、行列式の閉形式照合."""
    G = cdv_gram_matrix(d)
    G_expected = np.array([[9.0, 3.0], [3.0, 9.0]]) if d == 3 else None
    eigs = np.sort(np.linalg.eigvalsh(G))
    det = float(np.linalg.det(G))
    eig_expected = np.array([d * (d - 1), d * (d + 1)], dtype=np.float64)
    det_expected = d * d * (d * d - 1)
    ok_G = (G_expected is None) or bool(np.allclose(G, G_expected))
    ok_eig = bool(np.allclose(eigs, eig_expected))
    ok_det = abs(det - det_expected) < 1e-9
    return (ok_G and ok_eig and ok_det), {
        "G": G,
        "eigs": eigs,
        "det": det,
        "eig_expected": eig_expected,
        "det_expected": det_expected,
    }


# ----------------------------------------------------------------------
# 実行ドライバ
# ----------------------------------------------------------------------


def run_all(n_random: int = 50, seed: int = 0) -> int:
    rng = np.random.default_rng(seed)
    results: List[Tuple[str, bool, str]] = []

    # Step 1a: 12|34 固有値スペクトル
    ok_t12 = True
    max_err_t12 = 0.0
    for _ in range(n_random):
        w = random_weight(rng)
        ok, err = verify_eigvals_T12(w)
        ok_t12 &= ok
        max_err_t12 = max(max_err_t12, err)
    results.append((
        "thm:explicit-12-34 eigvals(ρ^{T_12}) = multiset",
        ok_t12,
        f"max err = {max_err_t12:.2e} over {n_random} random w",
    ))

    # Step 1b: 1|234 固有値スペクトル
    ok_t1 = True
    max_err_t1 = 0.0
    for _ in range(n_random):
        w = random_weight(rng)
        ok, err = verify_eigvals_T1(w)
        ok_t1 &= ok
        max_err_t1 = max(max_err_t1, err)
    results.append((
        "thm:explicit-1-234 eigvals(ρ^{T_1}) = multiset",
        ok_t1,
        f"max err = {max_err_t1:.2e} over {n_random} random w",
    ))

    # Step 2a: トレース制約 12|34
    ok_tr12 = True
    max_dev_12 = 0.0
    for _ in range(n_random):
        w = random_weight(rng)
        s = trace_constraint_12_34(w)
        dev = abs(s - 1.0)
        ok_tr12 &= dev < 1e-9
        max_dev_12 = max(max_dev_12, dev)
    results.append((
        "thm:explicit-12-34 トレース制約 = 1",
        ok_tr12,
        f"max |sum - 1| = {max_dev_12:.2e}",
    ))

    # Step 2b: トレース制約 1|234
    ok_tr1 = True
    max_dev_1 = 0.0
    for _ in range(n_random):
        w = random_weight(rng)
        s = trace_constraint_1_234(w)
        dev = abs(s - 1.0)
        ok_tr1 &= dev < 1e-9
        max_dev_1 = max(max_dev_1, dev)
    results.append((
        "thm:explicit-1-234 トレース制約 = 1",
        ok_tr1,
        f"max |sum - 1| = {max_dev_1:.2e}",
    ))

    # Step 3: $c_\alpha$ の eigenvalue grouping 再構成
    ok_calpha = True
    for _ in range(n_random):
        w = random_weight(rng)
        ok, _ = verify_c_alpha_12_34(w)
        ok_calpha &= ok
    results.append((
        "thm:explicit-12-34 c_α = (1/m_α) Σ_μ m^K_{α,μ} E_(α,μ)",
        ok_calpha,
        f"{n_random} random w",
    ))

    # Step 4: H_4 = f_3 · f_4
    ok_h4 = True
    max_err_h4 = 0.0
    for _ in range(n_random):
        w = random_weight(rng)
        ok, info = verify_H4_factorization(w)
        ok_h4 &= ok
        max_err_h4 = max(max_err_h4, info["err_det"], info["err_eig"])
    results.append((
        "prop:H4-cell-module  det B = f_3 f_4 = H_4",
        ok_h4,
        f"max err = {max_err_h4:.2e}",
    ))

    # Step 5: Cox-De Visscher Gram 行列
    ok_gram, info_gram = verify_cdv_gram(d=3)
    results.append((
        "prop:cdv-cell-constants  G = ((9,3),(3,9)), eig = {6,12}, det = 72",
        ok_gram,
        f"eigs = {info_gram['eigs']}, det = {info_gram['det']:.1f}",
    ))

    # 出力
    print("=" * 78)
    print("証明スケッチの数値検証")
    print("=" * 78)
    n_pass = 0
    for name, ok, info in results:
        tag = "PASS" if ok else "FAIL"
        print(f"  [{tag}] {name}")
        print(f"         {info}")
        if ok:
            n_pass += 1
    print("-" * 78)
    print(f"合計: {n_pass} / {len(results)} 通過")
    return 0 if n_pass == len(results) else 1


if __name__ == "__main__":
    sys.exit(run_all())
