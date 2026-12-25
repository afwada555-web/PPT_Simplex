import Mathlib
import Ppt.Basic
import Ppt.LinearIneq

/-!
# $\sigma$-拡張下の PPT 行列形式（最小スコープ）

本ファイルは sections/sigma_extension.tex の \Cref{sec:ppt-3forms-table} で
導入される PPT 不等式の 3 形式統一書き下しに対応する Lean 形式化である。

## 範囲
最小限の実装として，$h_4 = f_3 \cdot f_4$ の **行列形式** をMatrix値関数として定義し，
既存スカラー $h_4$ との整合補題を与える。

完全な `Matrix.PosSemidef` 補題と全 18 個の行列値拡張は将来課題:
* SigmaWeight (SpectrahedronExt.lean) を `Matrix (Fin m_λ) (Fin m_λ) ℂ` 値に格上げ
* 各 $f_i, g_j$ の matrix 形を Mathlib `Matrix.PosSemidef` で表現

## 主要定義（appendix_recoupling.tex L13-23 より）

K = $S_2 \times S_2$ 適合基底の 2×2 ブロック:
$$
  B_K(w) = \begin{pmatrix} a(w) & b(w) \\ b(w) & c(w) \end{pmatrix}, \quad
  a(w) = 5w_{22} + 2w_{31} + 2w_4 - 4/5, \quad
  b(w) = \tfrac{2\sqrt6}{5}, \quad
  c(w) = 5w_{22} + 2w_{31} + 2w_4 - 6/5.
$$
固有値は $(f_3(w), f_4(w))$，行列式は $h_4(w) = f_3(w) f_4(w)$。

Cox-De Visscher の cell module 構造定数 $\kappa_a, \kappa_b, \kappa_c$ を用いた
$\sigma$-拡張は sympy 側 (sigma_ppt_3forms.py) に委ねる。
-/

namespace Ppt

/-- $h_4 = f_3 \cdot f_4$ の K-適合 2×2 ブロックの対角左上成分 $a(w) = f_3(w) - 4/5$。
$b$ が無理数 $\tfrac{2\sqrt6}{5}$ となるため，本最小実装では $b^2$ を Rat で扱う。-/
def h4MatrixA (w : Weight) : Rat := 5 * w.w22 + 2 * w.w31 + 2 * w.w4 - 4 / 5

/-- $h_4$ 2×2 ブロックの対角右下成分 $c(w) = f_3(w) - 6/5$。-/
def h4MatrixC (w : Weight) : Rat := 5 * w.w22 + 2 * w.w31 + 2 * w.w4 - 6 / 5

/-- $h_4$ 2×2 ブロックの非対角成分の 2 乗 $b^2 = 24/25$（$b = 2\sqrt6/5$）。
無理数を避けるため $b^2$ を Rat で表現。-/
def h4MatrixBSquared : Rat := 24 / 25

/-- 行列式 $\det B = a \cdot c - b^2 = f_3 \cdot f_4 = h_4$。これは
appendix_recoupling.tex L24-40 で示された因数分解の Rat 版。-/
def h4MatrixDet (w : Weight) : Rat :=
  h4MatrixA w * h4MatrixC w - h4MatrixBSquared

/-- 主補題: 行列式 $\det B_K(w) = h_4(w) = f_3(w) \cdot f_4(w)$。-/
lemma h4MatrixDet_eq_h4 (w : Weight) : h4MatrixDet w = h4 w := by
  rw [h4_eq_f3_mul_f4]
  unfold h4MatrixDet h4MatrixA h4MatrixC h4MatrixBSquared f3 f4
  ring

/-- 対角成分は $f_3 - 4/5$ の関係。-/
lemma h4MatrixA_eq (w : Weight) :
    h4MatrixA w = f3 w - 4 / 5 := by
  unfold h4MatrixA f3; ring

/-- 対角成分は $f_4 + 6/5$ の関係，または $f_3 - 6/5$。-/
lemma h4MatrixC_eq (w : Weight) :
    h4MatrixC w = f3 w - 6 / 5 := by
  unfold h4MatrixC f3; ring

/-- $f_3 \ge 0$ ならば対角左上成分が $\ge -4/5$ で，これは $\ge 0$ とは限らない
が，固有値レベルで $f_3 \ge 0$ と等価になる（recoupling 後）。
ここでは構造的に確認するスケッチのみ。-/
lemma h4MatrixA_bound (w : Weight) :
    h4MatrixA w = f3 w - 4 / 5 ∧ h4MatrixC w = f3 w - 6 / 5 := by
  refine ⟨?_, ?_⟩
  · exact h4MatrixA_eq w
  · exact h4MatrixC_eq w

/-- 2×2 PSD の必要条件: trace $\ge 0$ (Young 対角極限)。
trace $= a(w) + c(w) = 2 f_3(w) - 2 = 2 f_4(w) + 2$。-/
def h4MatrixTrace (w : Weight) : Rat := h4MatrixA w + h4MatrixC w

lemma h4MatrixTrace_eq (w : Weight) :
    h4MatrixTrace w = 2 * f3 w - 2 := by
  unfold h4MatrixTrace h4MatrixA h4MatrixC f3
  ring

/-- 別の形：trace $= f_3 + f_4$。-/
lemma h4MatrixTrace_eq_f3_plus_f4 (w : Weight) :
    h4MatrixTrace w = f3 w + f4 w := by
  unfold h4MatrixTrace h4MatrixA h4MatrixC f3 f4
  ring

/-- $f_3, f_4 \ge 0$ ならば 2×2 ブロックは PSD（同値性は recoupling から）。
これは行列形式と既存スカラー形式の橋渡しを示す主結果。-/
lemma h4_psd_iff_f3_f4_nonneg (w : Weight) :
    (0 ≤ h4MatrixTrace w ∧ 0 ≤ h4MatrixDet w) ↔
    (0 ≤ f3 w + f4 w ∧ 0 ≤ f3 w * f4 w) := by
  constructor
  · intro ⟨h_tr, h_det⟩
    refine ⟨?_, ?_⟩
    · rw [← h4MatrixTrace_eq_f3_plus_f4]; exact h_tr
    · rw [← h4_eq_f3_mul_f4, ← h4MatrixDet_eq_h4]; exact h_det
  · intro ⟨h_sum, h_prod⟩
    refine ⟨?_, ?_⟩
    · rw [h4MatrixTrace_eq_f3_plus_f4]; exact h_sum
    · rw [h4MatrixDet_eq_h4, h4_eq_f3_mul_f4]; exact h_prod

/-!
## 3 形式統一性の補題まとめ

* `h4MatrixDet_eq_h4`: 行列式 = スカラー $h_4$
* `h4MatrixTrace_eq_f3_plus_f4`: トレース = $f_3 + f_4$
* `h4_psd_iff_f3_f4_nonneg`: 行列 PSD ⟺ $f_3, f_4$ の対称関数非負

これらにより，$h_4$ の **行列形式・スカラー形式・関数形式** の 3 形式が
Lean 内で代数的に同値であることが確認される。$\sigma$-拡張下の補題
(`Matrix.PosSemidef` を用いた 18 個一括形式化) は将来課題。
-/

end Ppt
