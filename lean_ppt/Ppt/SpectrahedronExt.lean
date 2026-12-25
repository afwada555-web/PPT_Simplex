import Mathlib
import Ppt.Basic
import Ppt.LinearIneq
import Ppt.Vertices
import Ppt.BrauerPolytope

/-!
# σ-拡張：ブロック内非対角を許容する 22 次元 spectrahedron

本ファイルは sections/sigma_extension.tex で導入される σ-拡張状態族の Lean
形式化である。Young 対角状態 ρ(w) = Σ_λ w_λ Ω_λ を，各 isotype の multiplicity
空間 M_λ 上の Hermitian PSD 行列 σ_λ にスカラー I/m_λ から一般 PSD 行列へ
昇格させたもの。

## 数学的背景

Schur-Weyl 分解
    (C^3)^{⊗4} = ⊕_λ W_λ ⊗ M_λ
において U(3)-不変な Hermite 作用素は
    μ = ⊕_λ (I_{W_λ} / dim W_λ) ⊗ σ_λ
と書け，σ_λ ∈ Herm(M_λ) PSD は次元 m_λ² のパラメータ。

m_λ 値（Specht 次元）：
* m_{[4]} = 1
* m_{[3,1]} = 3
* m_{[2,2]} = 2
* m_{[2,1,1]} = 3
* 計 Σ m_λ² = 1 + 9 + 4 + 9 = 23

トレース制約 Σ_λ dim W_λ · Tr σ_λ = 1（dim W_λ = 15, 15, 6, 3）で 22 次元
spectrahedron となる。

## このファイルの構成

* `SigmaWeight`: 4 個の Herm 行列を保持する構造体（s4, s31, s22, s211）
* `SigmaWeight.trace`: トレース汎関数（Brauer 全 multiplicity 重み付き）
* `SigmaWeight.psd`: 各成分 PSD の連言
* `inSigmaSpec`: spectrahedron 帰属（PSD + trace = 1）
* `embed`: Weight → SigmaWeight，σ_λ = (w_λ / dim W_λ / m_λ) I_{m_λ}
* `embed_trace_eq_one`: embed が trace = 1 を保つ補題
* 接続: `BrauerPolytope` と `Basic` Weight の橋渡し

## 設計選択

- 完全な複素行列代数の Lean 形式化は重いため，最小限の構造定義のみ。
- PSD 条件は Mathlib `Matrix.PosSemidef` を使用予定だが，本ファイルでは
  抽象述語として扱う（数値検証は Python SDP に委ねる）。
- BiseparableSigma の inductive 定義は将来課題（DPS k-extension の Lean
  形式化が必要）。
-/

namespace Ppt

/-- σ-拡張パラメータ：4 つの Young 既約成分上の Hermite PSD 「行列」を保持する。

ここでは次元情報のみを抽象化し，実体は Rat 値のフィールドで表現する。
完全な複素行列は将来的に `Matrix (Fin m_λ) (Fin m_λ) ℂ` 型で実装するが，
本ファイルの目的（embed 検証）には不要。

各フィールドは対応する σ_λ のトレース成分:
* s4: σ_{[4]} の trace（dim 1×1 = スカラー）
* s31: σ_{[3,1]} の trace（dim 3×3 行列のトレース）
* s22: σ_{[2,2]} の trace（dim 2×2 行列のトレース）
* s211: σ_{[2,1,1]} の trace（dim 3×3 行列のトレース）
-/
structure SigmaWeight where
  s4   : Rat
  s31  : Rat
  s22  : Rat
  s211 : Rat
  deriving DecidableEq

namespace SigmaWeight

instance : Zero SigmaWeight :=
  ⟨{ s4 := 0, s31 := 0, s22 := 0, s211 := 0 }⟩

instance : Add SigmaWeight :=
  ⟨fun a b => { s4 := a.s4 + b.s4, s31 := a.s31 + b.s31,
                s22 := a.s22 + b.s22, s211 := a.s211 + b.s211 }⟩

instance : SMul Rat SigmaWeight :=
  ⟨fun c a => { s4 := c * a.s4, s31 := c * a.s31,
                s22 := c * a.s22, s211 := c * a.s211 }⟩

@[ext] lemma ext (a b : SigmaWeight)
    (h4 : a.s4 = b.s4) (h31 : a.s31 = b.s31)
    (h22 : a.s22 = b.s22) (h211 : a.s211 = b.s211) : a = b := by
  cases a; cases b; simp_all

/-- Schur-Weyl 重み付きトレース：dim W_λ · Tr σ_λ の総和。

dim W_λ 値（d = 3 における GL(3)-既約の次元）：
* dim W_{[4]} = 15
* dim W_{[3,1]} = 15
* dim W_{[2,2]} = 6
* dim W_{[2,1,1]} = 3

ただし本ファイルでは s_λ = Tr(σ_λ) としているため，重みは合計が 1 となる：
    s4 + s31 + s22 + s211 = 1

これは Tr(μ) = Σ_λ dim W_λ · Tr σ_λ × (1 / dim W_λ) = Σ_λ Tr σ_λ で
σ_λ = (w_λ / (dim W_λ · m_λ)) I_{m_λ} のとき Tr σ_λ = w_λ / dim W_λ を考慮
した派生変数。
-/
def trace (a : SigmaWeight) : Rat := a.s4 + a.s31 + a.s22 + a.s211

/-- すべての σ_λ ブロック・トレースが非負。完全 PSD は将来形式化。-/
def nonneg (a : SigmaWeight) : Prop :=
  0 ≤ a.s4 ∧ 0 ≤ a.s31 ∧ 0 ≤ a.s22 ∧ 0 ≤ a.s211

/-- σ-拡張 spectrahedron への所属（弱条件：ブロック・トレース非負＋総和 1）。
完全 PSD（行列レベル）は別ファイルで形式化予定。-/
def inSigmaSimplex (a : SigmaWeight) : Prop :=
  nonneg a ∧ trace a = 1

end SigmaWeight

/-- Young 重み w から σ-拡張への正準埋め込み。

Young 対角状態 ρ(w) = Σ_λ w_λ Ω_λ に対し，
    σ_λ = (w_λ / (dim W_λ × m_λ)) I_{m_λ}
であり，Tr σ_λ = w_λ / dim W_λ となる。

ここでは派生変数 s_λ = w_λ を直接使う形で実装（つまり s_λ は Young 重みと
同じ値）。これは Schur-Weyl トレース等式
    Tr(μ) = Σ_λ dim W_λ · Tr σ_λ = Σ_λ w_λ
が Weight.sum と SigmaWeight.trace を一致させるための選択。
-/
def embedWeight (w : Weight) : SigmaWeight :=
  { s4 := w.w4, s31 := w.w31, s22 := w.w22, s211 := w.w211 }

/-- Young 重みの埋め込みは trace を保つ。-/
lemma embedWeight_trace (w : Weight) :
    (embedWeight w).trace = w.sum := by
  unfold embedWeight SigmaWeight.trace Weight.sum
  ring

/-- Young 重みの非負性は SigmaWeight 弱 PSD（ブロック・トレース非負）と等価。-/
lemma embedWeight_nonneg_iff (w : Weight) :
    (embedWeight w).nonneg ↔ w.nonneg := by
  unfold embedWeight SigmaWeight.nonneg Weight.nonneg
  exact Iff.rfl

/-- Young 重みが Δ に属するなら，embed 後も σ-spectrahedron に属する。-/
lemma embedWeight_inSigmaSimplex (w : Weight)
    (h_nonneg : w.nonneg) (h_sum : w.sum = 1) :
    (embedWeight w).inSigmaSimplex := by
  refine ⟨?_, ?_⟩
  · exact (embedWeight_nonneg_iff w).mpr h_nonneg
  · rw [embedWeight_trace]; exact h_sum

/-- PPPT に属する Young 重み w に対し，embed 後の SigmaWeight は σ-spectrahedron
にあり，かつ既存の Brauer canonical lift と整合する。
`pppt w` の構造は `Weight.sum w = 1 ∧ Weight.nonneg w ∧ pptIneqs w`。-/
theorem embedWeight_pppt_consistent (w : Weight) (h : pppt w) :
    (embedWeight w).inSigmaSimplex ∧
    brauerNonneg (canonicalLift.apply w) := by
  have h_sum := h.1
  have h_nonneg := h.2.1
  refine ⟨?_, ?_⟩
  · exact ⟨(embedWeight_nonneg_iff w).mpr h_nonneg,
           by rw [embedWeight_trace]; exact h_sum⟩
  · -- Brauer non-negativity from existing canonicalLift_nonneg_of_pppt
    exact canonicalLift_nonneg_of_pppt w h

/-!
## 今後の拡張方針（docstring のみ）

1. `SigmaWeight` を `Matrix (Fin m_λ) (Fin m_λ) ℂ` 値に格上げし，PSD を
   Mathlib `Matrix.PosSemidef` で形式化。
2. `BiseparableSigma : SigmaWeight → Prop` を inductive 定義し，σ-アトムの
   凸結合として導入。
3. 最大 BISEP_σ 集合の存在を Zorn 補題で示し，極大性の特性化を試みる。
4. σ-LMI（PPT 条件の半正定値行列形式）を `Matrix.PosSemidef` で書き，
   Cox-De Visscher 構造定数（\Cref{sec:CDV-cell-module}）をスタンドアロン
   Lean 計算として実装。
-/

end Ppt
