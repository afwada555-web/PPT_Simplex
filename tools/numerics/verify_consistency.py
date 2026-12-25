#!/usr/bin/env python3
r"""
verify_consistency.py — 公式の整合性検査（対称性・退化・基底ケース）.

本スクリプトは既存検証と重複しない新規分のみを収める。検査の動機は
二つの一般的検算手法である:

* 特殊化・退化値: 一般式に都合のよい値を入れ、独立に既知の事実と照合する
  （二項定理 $(x+y)^n$ に $x=y=1$ を入れて $2^n$ を得る類）。本系では
  4-qutrit の枠組みを 2-qutrit へ退化させ、既知の Werner PPT 境界と照合する。
* 対称性: 結果が持つべき対称性（$S_4$ 軌道不変性）を機械的に確認する。

新規検査（A/B/C）:

* A. 対称性（$S_4$ 軌道不変） — \Cref{cor:bipartition-reduction}
    - A1: $\rho(w)^{T_X}$ のスペクトルが 2|2 軌道 $\{T_{12},T_{13},T_{14}\}$
      で一致し、1|3 軌道 $\{T_1,T_2,T_3,T_4\}$ で一致する。
    - A2: 6 個の転置期待値 $\Tr(F_{ij}\rho(w))$ が一致し、和が
      $\mathrm{swapValue}(w) = 6w_4 + 2w_{31} - 2w_{211}$（Witness.lean）に等しい。

* B. 退化・特殊値
    - B1: 純積計算基底 $\ket{abcd}$ の重み $w = \Phi(\ket{abcd}\bra{abcd})$ が
      PPPT に入る（$f_i,g_j \ge 0$）かつ $\mathrm{swapValue}(w) \ge 2/3$。
      純積は完全分離可能ゆえ既知の帰結。$\mathbb Q$ 上で厳密に検査する。

* C. n=2 基底ケース（2-qutrit Werner への退化） — \Cref{con:n-brauer}
    - C1: $\rho(p) = (1-p)\Omega_{[2]} + p\,\Omega_{[1,1]}$ の部分転置固有値
      $= (1+p)/12$（重複 8）, $(1-2p)/3$（重複 1）。
    - C2: $\mathrm{PPT} \iff p \le 1/2$。
    - C3: $\Tr(F\rho(p)) = 1-2p$、分離可能境界 $\Tr(F\rho) \ge 0 \iff p \le 1/2$
      （4-qutrit の $\Tr(S\rho)\ge 2/3$ の n=2 類比）。
    - C4: $\dim Z(\Phi_3(B_{1,1}(3))) = 2$、階層 $(2,5,8,13)$（algebra.tex の表）。
    - C5–C8: アイソトロピック状態 $\rho_{\mathrm{iso}}(F) = F P_+ + \frac{1-F}{d^2-1}(I-P_+)$
      （n=2 base case の部分転置側、$\Phi_3(B_{1,1}(3)) = \Delta_B$ 基底）。固有値
      $F, (1-F)/8$；$\rho_{\mathrm{iso}}^T$ 固有値 $(1+3F)/12$（×6）, $(1-3F)/6$（×3）で
      PPT $\iff F \le 1/3$；部分転置双対 $\rho_W(p)^{T_1} = \rho_{\mathrm{iso}}((1-2p)/3)$；
      中心特性 $c_{(\emptyset,\emptyset)}=F$, $c_{([1],[1])}=(1-F)/8$。

既存に委ねる項目（本スクリプトでは再実装しない）:

* $T_{12}/T_1$ スペクトル ↔ $f/g$ multiset、トレース制約 $=1$、$H_4=f_3 f_4$、
  CDV Gram、$c_\alpha$ 再構成 — verify_sketches.py
* 頂点 V1–V6 の PPT 成立 — Lean (Vertices.lean)
* V2 のスワップ値 $66/115$ — Witness.lean / verify_swap_witness.py
* CCNR、最大混合 $I/81$ — realignment.py
* 軌道・不動点 $\rho(w_*)=I/81$ — verify_orbit_hull.py

使い方::

    python3 -m tools.numerics.verify_consistency
"""
from __future__ import annotations

import sys
from fractions import Fraction
from itertools import product
from typing import Dict, Iterator, List, Sequence, Tuple

import numpy as np

from tools.sigma_extension.sigma_param import (
    D_QUTRIT,
    U_sigma_dict,
    YOUNG_LABELS,
    partial_transpose,
    young_diag_density,
    young_projectors,
)
from tools.numerics.verify_sketches import f_forms, random_weight


# ----------------------------------------------------------------------
# 公式の正準形（Lean と一致）
# ----------------------------------------------------------------------


def swap_value(w: Sequence) -> object:
    """$\\mathrm{swapValue}(w) = 6w_4 + 2w_{31} - 2w_{211}$（Witness.lean）.

    整数係数のため float / Fraction いずれの入力でも厳密に評価される。
    """
    w4, w31, _w22, w211 = w
    return 6 * w4 + 2 * w31 - 2 * w211


def g_forms_rational(w4, w31, w22) -> Dict[str, object]:
    """6 個の $g_j(w)$ を有理係数で評価する（LinearIneq.lean と一致）.

    verify_sketches.g_forms は数値固有値計算用に float 係数を使うため、
    $\\mathbb Q$ 上の厳密な符号判定には本関数を用いる。
    """
    return {
        "g1": -w31 + 9 * w4,
        "g2": w31 + w4,
        "g3": Fraction(5, 4) * w22 + Fraction(2, 3) * w31 + Fraction(1, 2) * w4 - Fraction(1, 2),
        "g4": -7 * w22 + 8 * w31 + 2 * w4 - 2,
        "g5": -w22 - w31 - w4 + 1,
        "g6": -5 * w22 - 8 * w31 - 10 * w4 + 10,
    }


# ----------------------------------------------------------------------
# A1: 部分転置スペクトルの $S_4$ 軌道不変性
# ----------------------------------------------------------------------

# 2|2 二分割の代表（complementary cut を除く 3 個）
ORBIT_22: Tuple[str, ...] = ("12", "13", "14")
# 1|3 二分割の代表（4 個）
ORBIT_13: Tuple[str, ...] = ("1", "2", "3", "4")


def _pt_spectrum(rho: np.ndarray, part: str) -> np.ndarray:
    """$\\rho^{T_{\\mathrm{part}}}$ の sort 済み実固有値."""
    M = partial_transpose(rho, part)
    return np.sort(np.linalg.eigvalsh((M + M.conj().T) / 2))


def verify_pt_orbit_invariance(w: Sequence[float], tol: float = 1e-9) -> Tuple[bool, float]:
    """2|2 軌道と 1|3 軌道で部分転置スペクトルが一致するか."""
    rho = young_diag_density(w)
    max_err = 0.0
    for orbit in (ORBIT_22, ORBIT_13):
        ref = _pt_spectrum(rho, orbit[0])
        for part in orbit[1:]:
            err = float(np.max(np.abs(_pt_spectrum(rho, part) - ref)))
            max_err = max(max_err, err)
    return max_err < tol, max_err


# ----------------------------------------------------------------------
# A2: 転置期待値 $\Tr(F_{ij}\rho)$ の対称性
# ----------------------------------------------------------------------

# 6 個の転置 (i,j), 1 <= i < j <= 4 を 0-index の S_4 タプルで表す
def _transposition(i: int, j: int) -> Tuple[int, ...]:
    sigma = list(range(4))
    sigma[i], sigma[j] = sigma[j], sigma[i]
    return tuple(sigma)


_PAIRS: Tuple[Tuple[int, int], ...] = tuple(
    (i, j) for i in range(4) for j in range(i + 1, 4)
)
_SWAP_OPS: Dict[Tuple[int, int], np.ndarray] = {
    (i, j): U_sigma_dict[_transposition(i, j)] for (i, j) in _PAIRS
}


def verify_swap_symmetry(w: Sequence[float], tol: float = 1e-9) -> Tuple[bool, float, float]:
    """6 個の $\\Tr(F_{ij}\\rho)$ が一致し、和が swapValue に等しいか."""
    rho = young_diag_density(w)
    vals = [float(np.real(np.trace(F @ rho))) for F in _SWAP_OPS.values()]
    spread = float(max(vals) - min(vals))
    total = sum(vals)
    err_total = abs(total - float(swap_value(w)))
    return (spread < tol and err_total < tol), spread, err_total


# ----------------------------------------------------------------------
# B1: 純積計算基底 $\ket{abcd}$ の退化検査
# ----------------------------------------------------------------------


def _flat_index(t: Sequence[int]) -> int:
    """テンソル添字 (a,b,c,d) → flat index（base-3, leftmost most significant）."""
    idx = 0
    for x in t:
        idx = idx * D_QUTRIT + int(x)
    return idx


def product_state_weights(t: Sequence[int]) -> Tuple[Fraction, ...]:
    r"""$w_\lambda = \bra{t} P_\lambda \ket{t}$ を $\mathbb Q$ 上で返す.

    $P_\lambda$ の対角成分は $P_\lambda = \sum_{ct}(f_\lambda/24)\chi^\lambda(ct)C_{ct}$
    より $24\,(P_\lambda)_{ii} \in \mathbb Z$。float から整数を復元して厳密化する。
    """
    flat = _flat_index(t)
    weights: List[Fraction] = []
    for label in YOUNG_LABELS:
        val = float(young_projectors[label][flat, flat])
        k = round(24 * val)
        if abs(24 * val - k) > 1e-6:
            raise AssertionError(f"非整数 24*w_{label}={24*val} for t={tuple(t)}")
        weights.append(Fraction(k, 24))
    return tuple(weights)


def verify_product_state_ppt_fsep(t: Sequence[int]) -> Tuple[bool, Dict[str, object]]:
    """純積 $\\ket{abcd}$ の重みが PPPT に入り swap bound を満たすか（厳密）."""
    w = product_state_weights(t)
    w4, w31, w22, _w211 = w
    sum_ok = sum(w) == 1
    F = f_forms(w4, w31, w22)
    G = g_forms_rational(w4, w31, w22)
    ppt_ok = all(v >= 0 for v in F.values()) and all(v >= 0 for v in G.values())
    fsep_ok = swap_value(w) >= Fraction(2, 3)
    ok = sum_ok and ppt_ok and fsep_ok
    return ok, {"w": w, "sum_ok": sum_ok, "ppt_ok": ppt_ok, "fsep_ok": fsep_ok}


def _state_type(t: Sequence[int]) -> Tuple[int, ...]:
    """値の重複度を降順タプルで返す（$\\ket{abcd}$ の型）."""
    counts: Dict[int, int] = {}
    for x in t:
        counts[x] = counts.get(x, 0) + 1
    return tuple(sorted(counts.values(), reverse=True))


# ----------------------------------------------------------------------
# C: n=2 基底ケース（2-qutrit Werner）
# ----------------------------------------------------------------------

_D2 = D_QUTRIT  # 3
_DIM2 = _D2 * _D2  # 9


def _swap_2qutrit() -> np.ndarray:
    """2-qutrit スワップ $F\\ket{ab} = \\ket{ba}$（9×9）."""
    F = np.zeros((_DIM2, _DIM2), dtype=np.float64)
    for a in range(_D2):
        for b in range(_D2):
            F[_D2 * b + a, _D2 * a + b] = 1.0
    return F


_F2 = _swap_2qutrit()
_I2 = np.eye(_DIM2)
_P_SYM = (_I2 + _F2) / 2.0       # Ω_[2] = P_sym / 6
_P_ANTI = (_I2 - _F2) / 2.0      # Ω_[1,1] = P_anti / 3


def _max_entangled_projector() -> np.ndarray:
    r"""$P_+ = \ketbra{\Phi^+}{\Phi^+}$, $\ket{\Phi^+} = d^{-1/2}\sum_a\ket{aa}$（Tr $=1$）."""
    omega = np.zeros(_DIM2, dtype=np.float64)
    for a in range(_D2):
        omega[_D2 * a + a] = 1.0
    return np.outer(omega, omega) / _D2


_PPLUS = _max_entangled_projector()


def werner_2qutrit(p: float) -> np.ndarray:
    r"""$\rho(p) = (1-p)\,\Omega_{[2]} + p\,\Omega_{[1,1]}$, $p = w_{[1,1]}$."""
    return (1 - p) * _P_SYM / 6.0 + p * _P_ANTI / 3.0


def _partial_transpose_2(M: np.ndarray) -> np.ndarray:
    """第 1 因子に関する部分転置 $M^{T_1}$（9×9）."""
    R = M.reshape(_D2, _D2, _D2, _D2)
    return np.transpose(R, (2, 1, 0, 3)).reshape(_DIM2, _DIM2)


def verify_werner_eigvals(p: float, tol: float = 1e-12) -> Tuple[bool, float]:
    """$\\rho(p)^{T_1}$ 固有値 $= (1+p)/12$ (×8), $(1-2p)/3$ (×1)."""
    rhoT = _partial_transpose_2(werner_2qutrit(p))
    eigs = np.sort(np.linalg.eigvalsh((rhoT + rhoT.conj().T) / 2))
    pred = np.sort(np.array([(1 + p) / 12.0] * 8 + [(1 - 2 * p) / 3.0]))
    err = float(np.max(np.abs(eigs - pred)))
    return err < tol, err


def verify_werner_ppt_boundary(p: float, tol: float = 1e-12) -> bool:
    """$\\mathrm{PPT} \\iff p \\le 1/2$ の照合."""
    rhoT = _partial_transpose_2(werner_2qutrit(p))
    min_eig = float(np.min(np.linalg.eigvalsh((rhoT + rhoT.conj().T) / 2)))
    ppt = min_eig >= -tol
    expected = p <= 0.5 + tol
    return ppt == expected


def verify_werner_swap(p: float, tol: float = 1e-12) -> Tuple[bool, float]:
    """$\\Tr(F\\rho(p)) = 1-2p$、分離境界 $\\ge 0 \\iff p \\le 1/2$."""
    val = float(np.real(np.trace(_F2 @ werner_2qutrit(p))))
    err = abs(val - (1 - 2 * p))
    sep = val >= -tol
    expected = p <= 0.5 + tol
    return (err < tol and sep == expected), err


def _partitions(m: int, max_len: int) -> Iterator[Tuple[int, ...]]:
    """$m$ の分割（高々 $\\mathrm{max\\_len}$ 行、各行 $\\ge 1$）を降順タプルで生成."""
    if m == 0:
        yield ()
        return

    def helper(remaining: int, max_part: int, parts: List[int]) -> Iterator[Tuple[int, ...]]:
        if remaining == 0:
            yield tuple(parts)
            return
        if len(parts) == max_len:
            return
        for part in range(min(remaining, max_part), 0, -1):
            yield from helper(remaining - part, part, parts + [part])

    yield from helper(m, m, [])


def brauer_center_dim(p: int, d: int = 3) -> int:
    r"""$\dim Z(\Phi_d(B_{p,p}(d))) = \#\{(\lambda^+,\lambda^-): |\lambda^+|=|\lambda^-|\le p,
    \ \ell(\lambda^+)+\ell(\lambda^-)\le d\}$（con:n-brauer）."""
    count = 0
    for r in range(0, p + 1):
        parts = list(_partitions(r, d))
        for lp in parts:
            for lm in parts:
                if len(lp) + len(lm) <= d:
                    count += 1
    return count


# ----------------------------------------------------------------------
# アイソトロピック状態（n=2 base case の部分転置側、B_{1,1}(3) = Δ_B 基底）
# ----------------------------------------------------------------------


def isotropic_2qutrit(F: float) -> np.ndarray:
    r"""$\rho_{\mathrm{iso}}(F) = F\,P_+ + \frac{1-F}{d^2-1}(I - P_+)$, $d=3$.

    $F = \bra{\Phi^+}\rho\ket{\Phi^+}$（fidelity）、$U\otimes\bar U$ 不変。
    """
    return F * _PPLUS + (1 - F) / (_DIM2 - 1) * (_I2 - _PPLUS)


def verify_isotropic_eigvals(F: float, tol: float = 1e-12) -> Tuple[bool, float]:
    """$\\rho_{\\mathrm{iso}}(F)$ 固有値 $= F$ (×1), $(1-F)/8$ (×8)、トレース $= 1$."""
    r = isotropic_2qutrit(F)
    eigs = np.sort(np.linalg.eigvalsh((r + r.conj().T) / 2))
    pred = np.sort(np.array([(1 - F) / (_DIM2 - 1)] * (_DIM2 - 1) + [F]))
    err = float(np.max(np.abs(eigs - pred)))
    tr_err = abs(float(np.real(np.trace(r))) - 1.0)
    return (err < tol and tr_err < tol), max(err, tr_err)


def verify_isotropic_ppt_boundary(F: float, tol: float = 1e-12) -> Tuple[bool, float]:
    """$\\rho_{\\mathrm{iso}}^{T}$ 固有値 $(1+3F)/12$（×6, 対称）, $(1-3F)/6$（×3, 反対称）、
    PPT $\\iff F \\le 1/3$（反対称固有値が境界、= 分離境界）."""
    rT = _partial_transpose_2(isotropic_2qutrit(F))
    eigs = np.sort(np.linalg.eigvalsh((rT + rT.conj().T) / 2))
    sym_mult = _D2 * (_D2 + 1) // 2          # 6
    anti_mult = _D2 * (_D2 - 1) // 2         # 3
    e_sym = (1 + _D2 * F) / (_D2 * (_D2 + 1))    # (1+3F)/12
    e_anti = (1 - _D2 * F) / (_D2 * (_D2 - 1))   # (1-3F)/6
    pred = np.sort(np.array([e_sym] * sym_mult + [e_anti] * anti_mult))
    err = float(np.max(np.abs(eigs - pred)))
    ppt = float(eigs[0]) >= -tol
    expected = F <= 1.0 / _D2 + tol
    return (err < tol and ppt == expected), err


def verify_werner_isotropic_duality(p: float, tol: float = 1e-12) -> Tuple[bool, float]:
    r"""部分転置双対 $\rho_W(p)^{T_1} = \rho_{\mathrm{iso}}(F)$, $F = (1-2p)/3$."""
    lhs = _partial_transpose_2(werner_2qutrit(p))
    F = (1 - (_D2 - 1) * p) / _D2          # (1-2p)/3
    rhs = isotropic_2qutrit(F)
    err = float(np.linalg.norm(lhs - rhs))
    return err < tol, err


def isotropic_brauer_characters(F: float) -> Tuple[float, float]:
    r"""$B_{1,1}(3)$ 中心特性 $(c_{(\emptyset,\emptyset)}, c_{([1],[1])})$."""
    r = isotropic_2qutrit(F)
    c0 = float(np.real(np.trace(_PPLUS @ r))) / float(np.real(np.trace(_PPLUS)))
    rest = _I2 - _PPLUS
    c1 = float(np.real(np.trace(rest @ r))) / float(np.real(np.trace(rest)))
    return c0, c1


def verify_isotropic_brauer_trace(F: float, tol: float = 1e-12) -> Tuple[bool, float]:
    """$c_{(\\emptyset,\\emptyset)}=F$, $c_{([1],[1])}=(1-F)/8$、$1\\cdot c_0 + 8\\cdot c_1 = 1$."""
    c0, c1 = isotropic_brauer_characters(F)
    err_c0 = abs(c0 - F)
    err_c1 = abs(c1 - (1 - F) / (_DIM2 - 1))
    err_tr = abs(1 * c0 + (_DIM2 - 1) * c1 - 1.0)
    return (err_c0 < tol and err_c1 < tol and err_tr < tol), max(err_c0, err_c1, err_tr)


# ----------------------------------------------------------------------
# 実行ドライバ
# ----------------------------------------------------------------------


def run_all(n_random: int = 50, seed: int = 0) -> int:
    rng = np.random.default_rng(seed)
    results: List[Tuple[str, bool, str]] = []

    # A1: 部分転置スペクトルの軌道不変性
    ok_orbit = True
    max_err_orbit = 0.0
    for _ in range(n_random):
        w = random_weight(rng)
        ok, err = verify_pt_orbit_invariance(w)
        ok_orbit &= ok
        max_err_orbit = max(max_err_orbit, err)
    results.append((
        "A1 cor:bipartition-reduction  spec(ρ^{T_X}) は 2|2 / 1|3 軌道で一致",
        ok_orbit,
        f"max err = {max_err_orbit:.2e}  (T12,T13,T14 と T1,T2,T3,T4, {n_random} random w)",
    ))

    # A2: 転置期待値の対称性
    ok_swap = True
    max_spread = 0.0
    max_err_tot = 0.0
    for _ in range(n_random):
        w = random_weight(rng)
        ok, spread, err_tot = verify_swap_symmetry(w)
        ok_swap &= ok
        max_spread = max(max_spread, spread)
        max_err_tot = max(max_err_tot, err_tot)
    results.append((
        "A2 Tr(F_ij ρ) は 6 対で一致、和 = swapValue(w)",
        ok_swap,
        f"max spread = {max_spread:.2e}, max |Σ - swapValue| = {max_err_tot:.2e}",
    ))

    # B1: 純積計算基底の退化検査（全 81 状態、厳密）
    ok_prod = True
    types_seen: Dict[Tuple[int, ...], Tuple[Fraction, ...]] = {}
    n_states = 0
    for t in product(range(D_QUTRIT), repeat=4):
        ok, info = verify_product_state_ppt_fsep(t)
        ok_prod &= ok
        n_states += 1
        types_seen.setdefault(_state_type(t), info["w"])
    type_repr = ", ".join(
        f"{tp}->({','.join(str(x) for x in w)})" for tp, w in sorted(types_seen.items(), reverse=True)
    )
    results.append((
        "B1 純積 |abcd⟩ の重み ∈ PPPT (f_i,g_j≥0) ∧ swapValue≥2/3（厳密 Q）",
        ok_prod,
        f"{n_states} 状態, 型→重み: {type_repr}",
    ))

    # C: n=2 基底ケース
    p_grid = list(np.linspace(0.0, 1.0, 21)) + [float(x) for x in rng.random(20)]

    ok_eig2 = True
    max_err_eig2 = 0.0
    for p in p_grid:
        ok, err = verify_werner_eigvals(p)
        ok_eig2 &= ok
        max_err_eig2 = max(max_err_eig2, err)
    results.append((
        "C1 con:n-brauer  ρ(p)^{T_1} eig = (1+p)/12 (×8), (1-2p)/3 (×1)",
        ok_eig2,
        f"max err = {max_err_eig2:.2e}  ({len(p_grid)} 個の p)",
    ))

    ok_ppt2 = all(verify_werner_ppt_boundary(p) for p in p_grid)
    results.append((
        "C2 2-qutrit Werner  PPT ⟺ p ≤ 1/2",
        ok_ppt2,
        f"{len(p_grid)} 個の p で境界一致",
    ))

    ok_swap2 = True
    max_err_swap2 = 0.0
    for p in p_grid:
        ok, err = verify_werner_swap(p)
        ok_swap2 &= ok
        max_err_swap2 = max(max_err_swap2, err)
    results.append((
        "C3 Tr(F ρ(p)) = 1-2p、分離境界 ≥0 ⟺ p ≤ 1/2",
        ok_swap2,
        f"max err = {max_err_swap2:.2e}",
    ))

    dims = tuple(brauer_center_dim(p) for p in (1, 2, 3, 4))
    ok_dim = dims == (2, 5, 8, 13)
    results.append((
        "C4 dim Z(Φ_3(B_{p,p}(3))) 階層（p=1 基底を含む）",
        ok_dim,
        f"(p=1..4) = {dims}  (expected (2,5,8,13))",
    ))

    # C5–C8: アイソトロピック状態（n=2 base case の部分転置側、B_{1,1}(3)）
    F_grid = list(np.linspace(0.0, 1.0, 21)) + [float(x) for x in rng.random(20)]

    ok_iso_eig = True
    max_err_iso_eig = 0.0
    for F in F_grid:
        ok, err = verify_isotropic_eigvals(F)
        ok_iso_eig &= ok
        max_err_iso_eig = max(max_err_iso_eig, err)
    results.append((
        "C5 ρ_iso(F) eig = F (×1), (1-F)/8 (×8)、トレース = 1",
        ok_iso_eig,
        f"max err = {max_err_iso_eig:.2e}  ({len(F_grid)} 個の F)",
    ))

    ok_iso_ppt = True
    max_err_iso_ppt = 0.0
    for F in F_grid:
        ok, err = verify_isotropic_ppt_boundary(F)
        ok_iso_ppt &= ok
        max_err_iso_ppt = max(max_err_iso_ppt, err)
    results.append((
        "C6 ρ_iso^T eig = (1+3F)/12 (×6), (1-3F)/6 (×3)、PPT ⟺ F ≤ 1/3（= 分離境界）",
        ok_iso_ppt,
        f"max err = {max_err_iso_ppt:.2e}",
    ))

    ok_dual = True
    max_err_dual = 0.0
    for p in p_grid:
        ok, err = verify_werner_isotropic_duality(p)
        ok_dual &= ok
        max_err_dual = max(max_err_dual, err)
    results.append((
        "C7 部分転置双対  ρ_W(p)^{T_1} = ρ_iso((1-2p)/3)",
        ok_dual,
        f"max ||·|| = {max_err_dual:.2e}",
    ))

    ok_iso_br = True
    max_err_iso_br = 0.0
    for F in F_grid:
        ok, err = verify_isotropic_brauer_trace(F)
        ok_iso_br &= ok
        max_err_iso_br = max(max_err_iso_br, err)
    results.append((
        "C8 B_{1,1}(3) 中心特性 c_(∅,∅)=F, c_([1],[1])=(1-F)/8、1·c_0+8·c_1=1",
        ok_iso_br,
        f"max err = {max_err_iso_br:.2e}",
    ))

    # 出力
    print("=" * 78)
    print("公式の整合性検査（対称性・退化・基底ケース）")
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
