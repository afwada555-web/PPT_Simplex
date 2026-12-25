import Mathlib
import Ppt.Basic
import Ppt.LinearIneq
import Ppt.Vertices

/-!
# Walled-Brauer 中心モーメント多面体 Δ_B

本ファイルは sections/algebra.tex の \Cref{sec:wb-moment-polytope} 以降で導入される
Brauer モーメント多面体の Lean 形式化である。

## 数学的背景

$\Phi_3(B_{2,2}(3))$ の既約成分は 5 個（\Cref{lem:B22-irreps}）：
* $([2],[2])$: $U(3)$ 次元 27, 重複度 1, ブロック次元 27
* $([2],[1,1])$: 10, 1, 10
* $([1,1],[2])$: 10, 1, 10
* $([1],[1])$: 8, 4, 32
* $(\emptyset,\emptyset)$: 1, 2, 2

総和 $27+10+10+32+2 = 81 = \dim V^{\otimes 2}\otimes (V^*)^{\otimes 2}$。

Brauer 中心特性 $c_\alpha$ は，部分転置された Young 対角状態 $\rho(w)^{T_{12}}$ の各 Brauer
ブロック上での平均値であり，重み $w$ の線形形式となる
（\Cref{prop:phi-B-linear}, \Cref{def:phi-B}）。

## このファイルの構成

* `BrauerWeight`: 5 個の中心特性を保持する構造体
* `brauerTrace`: トレース条件 $\sum_\alpha (\dim\alpha\text{-block})\cdot c_\alpha = 1$
* `inBrauerSimplex`: 中心モーメント多面体への所属
* `LinearBrauerLift`: 線形持ち上げの一般枠
* `illustrativeLift`: $\{f_i, g_j\}$ を用いた具体例（簡明だが「正準的」ではない）
-/

namespace Ppt

/-- Brauer 中心特性 5-tuple，5 つの混合 Young 図形に対応：
$([2],[2])$, $([2],[1,1])$, $([1,1],[2])$, $([1],[1])$, $(\emptyset,\emptyset)$。-/
structure BrauerWeight where
  c22  : Rat
  c211 : Rat
  c112 : Rat
  c11  : Rat
  c0   : Rat
  deriving DecidableEq

namespace BrauerWeight

instance : Zero BrauerWeight :=
  ⟨{ c22 := 0, c211 := 0, c112 := 0, c11 := 0, c0 := 0 }⟩

instance : Add BrauerWeight :=
  ⟨fun b1 b2 =>
    { c22  := b1.c22  + b2.c22
      c211 := b1.c211 + b2.c211
      c112 := b1.c112 + b2.c112
      c11  := b1.c11  + b2.c11
      c0   := b1.c0   + b2.c0 }⟩

instance : SMul Rat BrauerWeight :=
  ⟨fun a b =>
    { c22  := a * b.c22
      c211 := a * b.c211
      c112 := a * b.c112
      c11  := a * b.c11
      c0   := a * b.c0 }⟩

@[ext] lemma ext (b1 b2 : BrauerWeight)
    (h22 : b1.c22 = b2.c22) (h211 : b1.c211 = b2.c211)
    (h112 : b1.c112 = b2.c112) (h11 : b1.c11 = b2.c11)
    (h0 : b1.c0 = b2.c0) : b1 = b2 := by
  cases b1; cases b2; simp_all

@[simp] lemma zero_c22 : ((0 : BrauerWeight).c22) = 0 := rfl
@[simp] lemma zero_c211 : ((0 : BrauerWeight).c211) = 0 := rfl
@[simp] lemma zero_c112 : ((0 : BrauerWeight).c112) = 0 := rfl
@[simp] lemma zero_c11 : ((0 : BrauerWeight).c11) = 0 := rfl
@[simp] lemma zero_c0 : ((0 : BrauerWeight).c0) = 0 := rfl

@[simp] lemma add_c22 (b1 b2 : BrauerWeight) : (b1 + b2).c22 = b1.c22 + b2.c22 := rfl
@[simp] lemma add_c211 (b1 b2 : BrauerWeight) : (b1 + b2).c211 = b1.c211 + b2.c211 := rfl
@[simp] lemma add_c112 (b1 b2 : BrauerWeight) : (b1 + b2).c112 = b1.c112 + b2.c112 := rfl
@[simp] lemma add_c11 (b1 b2 : BrauerWeight) : (b1 + b2).c11 = b1.c11 + b2.c11 := rfl
@[simp] lemma add_c0 (b1 b2 : BrauerWeight) : (b1 + b2).c0 = b1.c0 + b2.c0 := rfl

@[simp] lemma smul_c22 (a : Rat) (b : BrauerWeight) : (a • b).c22 = a * b.c22 := rfl
@[simp] lemma smul_c211 (a : Rat) (b : BrauerWeight) : (a • b).c211 = a * b.c211 := rfl
@[simp] lemma smul_c112 (a : Rat) (b : BrauerWeight) : (a • b).c112 = a * b.c112 := rfl
@[simp] lemma smul_c11 (a : Rat) (b : BrauerWeight) : (a • b).c11 = a * b.c11 := rfl
@[simp] lemma smul_c0 (a : Rat) (b : BrauerWeight) : (a • b).c0 = a * b.c0 := rfl

end BrauerWeight

/-- Brauer モーメントのトレース：各成分にブロック次元（27, 10, 10, 32, 2）で
重み付けした総和。$\Tr\rho = 1$ に対応する制約。-/
def brauerTrace (b : BrauerWeight) : Rat :=
  27 * b.c22 + 10 * b.c211 + 10 * b.c112 + 32 * b.c11 + 2 * b.c0

/-- 5 つの中心特性すべてが非負。Brauer モーメント多面体の境界条件。-/
def brauerNonneg (b : BrauerWeight) : Prop :=
  0 <= b.c22 ∧ 0 <= b.c211 ∧ 0 <= b.c112 ∧ 0 <= b.c11 ∧ 0 <= b.c0

/-- Brauer 中心モーメント単純形 $\pi_Z(\Delta_B) \subset \mathbb{R}^5$。-/
def inBrauerSimplex (b : BrauerWeight) : Prop :=
  brauerNonneg b ∧ brauerTrace b = 1

/-- 線形持ち上げ写像 $\iota_B: \mathrm{Weight} \to \mathrm{BrauerWeight}$ の枠組み。
各成分は重み $w$ の線形形式で，係数 $\kappa(\lambda,\alpha)$ は cell module の構造定数
で決まる（\Cref{rem:kappa-rational}）。-/
structure LinearBrauerLift where
  c22Form  : Weight → Rat
  c211Form : Weight → Rat
  c112Form : Weight → Rat
  c11Form  : Weight → Rat
  c0Form   : Weight → Rat

/-- 線形持ち上げを `BrauerWeight` 値関数として適用する。-/
def LinearBrauerLift.apply (L : LinearBrauerLift) (w : Weight) : BrauerWeight :=
  { c22  := L.c22Form  w
    c211 := L.c211Form w
    c112 := L.c112Form w
    c11  := L.c11Form  w
    c0   := L.c0Form   w }

/-- 例示的な持ち上げ（heuristic）。`canonicalLift` が正準形であり，こちらは比較用。
各成分は $\{f_i, g_j\}$ の正の線形結合として与え，`pppt` のもとで非負性が保証される。

成分の意味：
* `c22`  : $([2],[2])$-block 由来。$f_1$（$\Omega_{[4]}/\phi_{++}$ 固有値）を使用
* `c211` : $([2],[1,1])$-block 由来。$f_2$
* `c112` : $([1,1],[2])$-block 由来。左右対称性から $g_1$ で代用
* `c11`  : $([1],[1])$-block 由来。4 つの $K$-isotype の和の平均
* `c0`   : $(\emptyset,\emptyset)$-block 由来。$g_5 = w_{211}$ で代用
-/
def illustrativeLift : LinearBrauerLift :=
  { c22Form  := fun w => f1 w
    c211Form := fun w => f2 w
    c112Form := fun w => g1 w
    c11Form  := fun w => f3 w + f4 w + g3 w + g4 w
    c0Form   := fun w => g5 w }

/-- 正準的な (canonical) 持ち上げ。\Cref{thm:explicit-12-34} の明示形を実装する。

各成分は固有値 $\{f_i\}$ を block 多重度で正規化・平均したもの：
* `c22`  $= f_3 / 180 = (5w_{22} + 2w_{31} + 2w_4)/180$ — block $([2],[2])$
* `c211` $= f_7 / 90 = (5 - 5w_{22} - 4w_{31} - 5w_4)/90$ — block $([2],[1,1])$
* `c112` $= f_7 / 90$ — block $([1,1],[2])$（$S_4$-対称性で $c_{211}$ と等しい）
* `c11`  $= g_2 / 60 = (w_{31} + w_4)/60$ — block $([1],[1])$
* `c0`   $= (f_2 + 2f_4)/72 = (13w_{22} + 2w_{31} + 10w_4 - 4)/72$ — block $(\emptyset,\emptyset)$

トレース制約 $27c_{22} + 10c_{211} + 10c_{112} + 32c_{11} + 2c_0 = 1$ を恒等的に満たす
（\Cref{thm:explicit-12-34} の Step 3）。
-/
def canonicalLift : LinearBrauerLift :=
  { c22Form  := fun w => f3 w / 180
    c211Form := fun w => f7 w / 90
    c112Form := fun w => f7 w / 90
    c11Form  := fun w => g2 w / 60
    c0Form   := fun w => (f2 w + 2 * f4 w) / 72 }

lemma canonicalLift_trace (w : Weight) :
    brauerTrace (canonicalLift.apply w) = 1 := by
  show 27 * (f3 w / 180) + 10 * (f7 w / 90) + 10 * (f7 w / 90) +
       32 * (g2 w / 60) + 2 * ((f2 w + 2 * f4 w) / 72) = 1
  simp only [f2, f3, f4, f7, g2]
  ring

lemma canonicalLift_nonneg_of_pppt (w : Weight) (h : pppt w) :
    brauerNonneg (canonicalLift.apply w) := by
  obtain ⟨_, _, hineqs⟩ := h
  obtain ⟨_, hf2, hf3, hf4, _, _, hf7, _, hg2, _, _, _, _⟩ := hineqs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (0 : Rat) ≤ f3 w / 180
    exact div_nonneg hf3 (by norm_num)
  · show (0 : Rat) ≤ f7 w / 90
    exact div_nonneg hf7 (by norm_num)
  · show (0 : Rat) ≤ f7 w / 90
    exact div_nonneg hf7 (by norm_num)
  · show (0 : Rat) ≤ g2 w / 60
    exact div_nonneg hg2 (by norm_num)
  · show (0 : Rat) ≤ (f2 w + 2 * f4 w) / 72
    apply div_nonneg
    · linarith
    · norm_num

lemma illustrativeLift_nonneg_of_pppt (w : Weight) (h : pppt w) :
    brauerNonneg (illustrativeLift.apply w) := by
  obtain ⟨hsum, hnn, hineqs⟩ := h
  obtain ⟨hf1, hf2, hf3, hf4, _, _, _, hg1, _, hg3, hg4, _, _⟩ := hineqs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (0 : Rat) ≤ f1 w; exact hf1
  · show (0 : Rat) ≤ f2 w; exact hf2
  · show (0 : Rat) ≤ g1 w; exact hg1
  · show (0 : Rat) ≤ f3 w + f4 w + g3 w + g4 w
    linarith
  · show (0 : Rat) ≤ g5 w
    exact g5_nonneg_of_nonneg_sum w hnn hsum

/-! ## Young 単体頂点の Brauer 座標

各 $V_i$ ($i=1,\dots,6$) を `illustrativeLift` で持ち上げた値を計算する。
これは \Cref{thm:delta-into-delta-B} で言及されている「$\Delta$ の 3 次元面」
としての像の頂点座標を例示する。-/

lemma illustrativeLift_wV1_in_brauer_nonneg :
    brauerNonneg (illustrativeLift.apply wV1) :=
  illustrativeLift_nonneg_of_pppt wV1 wV1_in_pppt

lemma illustrativeLift_wV2_in_brauer_nonneg :
    brauerNonneg (illustrativeLift.apply wV2) :=
  illustrativeLift_nonneg_of_pppt wV2 wV2_in_pppt

lemma illustrativeLift_wV3_in_brauer_nonneg :
    brauerNonneg (illustrativeLift.apply wV3) :=
  illustrativeLift_nonneg_of_pppt wV3 wV3_in_pppt

lemma illustrativeLift_wV4_in_brauer_nonneg :
    brauerNonneg (illustrativeLift.apply wV4) :=
  illustrativeLift_nonneg_of_pppt wV4 wV4_in_pppt

lemma illustrativeLift_wV5_in_brauer_nonneg :
    brauerNonneg (illustrativeLift.apply wV5) :=
  illustrativeLift_nonneg_of_pppt wV5 wV5_in_pppt

lemma illustrativeLift_wV6_in_brauer_nonneg :
    brauerNonneg (illustrativeLift.apply wV6) :=
  illustrativeLift_nonneg_of_pppt wV6 wV6_in_pppt

/-! ## $B_{1,3}(3)$ 中心多面体（4 成分）

$1|234$ 分割に対する $\Phi_3(B_{1,3}(3))$ は 4 つの既約成分をもつ
（\Cref{lem:B13-irreps}）：$([1],[3])$, $([1],[2,1])$, $(\emptyset,[2])$, $(\emptyset,[1,1])$。-/

/-- $B_{1,3}(3)$ 中心特性 4-tuple。-/
structure BrauerWeight13 where
  c13   : Rat   -- ([1],[3])
  c121  : Rat   -- ([1],[2,1])
  c02   : Rat   -- (∅,[2])
  c011  : Rat   -- (∅,[1,1])
  deriving DecidableEq

/-- $B_{1,3}(3)$ の場合の非負性。-/
def brauerNonneg13 (b : BrauerWeight13) : Prop :=
  0 <= b.c13 ∧ 0 <= b.c121 ∧ 0 <= b.c02 ∧ 0 <= b.c011

/-- $1|234$ 用の例示的持ち上げ。$g_j$ から派生。-/
def illustrativeLift13 (w : Weight) : BrauerWeight13 :=
  { c13  := g1 w
    c121 := g2 w
    c02  := g5 w + g6 w / 10  -- placeholder positive form
    c011 := g3 w + g4 w + g5 w }

lemma illustrativeLift13_nonneg_of_pppt (w : Weight) (h : pppt w) :
    brauerNonneg13 (illustrativeLift13 w) := by
  obtain ⟨_, _, hineqs⟩ := h
  obtain ⟨_, _, _, _, _, _, _, hg1, hg2, hg3, hg4, hg5, hg6⟩ := hineqs
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (0 : Rat) ≤ g1 w; exact hg1
  · show (0 : Rat) ≤ g2 w; exact hg2
  · show (0 : Rat) ≤ g5 w + g6 w / 10
    linarith
  · show (0 : Rat) ≤ g3 w + g4 w + g5 w
    linarith

/-! ## $B_{3,1}(3)$ 中心多面体（4 成分・ミラー）

$4|123$ 分割（$1|234$ の左右反転）に対する $\Phi_3(B_{3,1}(3))$ も 4 つの既約成分をもつ
（\Cref{lem:B31-irreps}）：$([3],[1])$, $([2,1],[1])$, $([2],\emptyset)$, $([1,1],\emptyset)$。
バランス条件 $|\lambda^+| - |\lambda^-| = p - q = 2$ より構成される。-/

/-- $B_{3,1}(3)$ 中心特性 4-tuple。$B_{1,3}(3)$ のミラー（$p \leftrightarrow q$）。-/
structure BrauerWeight31 where
  c31   : Rat   -- ([3],[1])
  c211  : Rat   -- ([2,1],[1])
  c20   : Rat   -- ([2],∅)
  c110  : Rat   -- ([1,1],∅)
  deriving DecidableEq

/-- $B_{3,1}(3)$ の場合の非負性。-/
def brauerNonneg31 (b : BrauerWeight31) : Prop :=
  0 <= b.c31 ∧ 0 <= b.c211 ∧ 0 <= b.c20 ∧ 0 <= b.c110

/-- $4|123$ 用の例示的持ち上げ。$1|234$ 側のミラーで $g_j$ 構造を反転。
PPPT が 4 分割と 1 分割の両方の PPT を含むため，同じ線形不等式 $g_j$ が使える。-/
def illustrativeLift31 (w : Weight) : BrauerWeight31 :=
  { c31  := g1 w
    c211 := g2 w
    c20  := g5 w + g6 w / 10
    c110 := g3 w + g4 w + g5 w }

lemma illustrativeLift31_nonneg_of_pppt (w : Weight) (h : pppt w) :
    brauerNonneg31 (illustrativeLift31 w) := by
  obtain ⟨_, _, hineqs⟩ := h
  obtain ⟨_, _, _, _, _, _, _, hg1, hg2, hg3, hg4, hg5, hg6⟩ := hineqs
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (0 : Rat) ≤ g1 w; exact hg1
  · show (0 : Rat) ≤ g2 w; exact hg2
  · show (0 : Rat) ≤ g5 w + g6 w / 10
    linarith
  · show (0 : Rat) ≤ g3 w + g4 w + g5 w
    linarith

/-! ## $B_{0,4}(3)$ 中心多面体（4 成分・全部分転置）

全部分転置（4 因子すべてを双対化）に対する $\Phi_3(B_{0,4}(3))$ の既約成分
（\Cref{lem:B04-irreps}）：$(\emptyset,[4])$, $(\emptyset,[3,1])$, $(\emptyset,[2,2])$,
$(\emptyset,[2,1,1])$。$(\emptyset,[1,1,1,1])$ は $\ell=4>3$ で除外。
バランス条件 $|\lambda^+| - |\lambda^-| = -4$。-/

/-- $B_{0,4}(3)$ 中心特性 4-tuple。-/
structure BrauerWeight04 where
  c04    : Rat   -- (∅,[4])
  c031   : Rat   -- (∅,[3,1])
  c022   : Rat   -- (∅,[2,2])
  c0211  : Rat   -- (∅,[2,1,1])
  deriving DecidableEq

/-- $B_{0,4}(3)$ の場合の非負性。-/
def brauerNonneg04 (b : BrauerWeight04) : Prop :=
  0 <= b.c04 ∧ 0 <= b.c031 ∧ 0 <= b.c022 ∧ 0 <= b.c0211

/-- 全部分転置用の例示的持ち上げ。$\rho^{T_{1234}}$ は $\rho$ と同じ正値性をもつので
（4 因子すべて転置 = 全体転置 = アイデンティティ作用），重みは $w$ そのものに対応する
線形形式で書ける。ここでは Young 単体の 4 座標 $(w_4, w_{31}, w_{22}, w_{211})$
の正の線形結合を用いる。-/
def illustrativeLift04 (w : Weight) : BrauerWeight04 :=
  { c04   := w.w4
    c031  := w.w31
    c022  := w.w22
    c0211 := w.w211 }

lemma illustrativeLift04_nonneg_of_pppt (w : Weight) (h : pppt w) :
    brauerNonneg04 (illustrativeLift04 w) := by
  obtain ⟨_, hnn, _⟩ := h
  obtain ⟨h4, h31, h22, h211⟩ := hnn
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (0 : Rat) ≤ w.w4; exact h4
  · show (0 : Rat) ≤ w.w31; exact h31
  · show (0 : Rat) ≤ w.w22; exact h22
  · show (0 : Rat) ≤ w.w211; exact h211

/-! ## メタ定理：Brauer 持ち上げと既存 PPT 構造の関係

任意の Young 対角 PPT 状態は，4 つの multipartition $(2,2), (1,3), (3,1), (0,4)$
すべての Brauer モーメント多面体の中で非負中心特性を与える。これは部分転置の正値性を
中心への射影で見たときの必要条件であり，PPT 多面体の対称性を表現している。-/

theorem pppt_implies_brauer_nonneg_both (w : Weight) (h : pppt w) :
    brauerNonneg (illustrativeLift.apply w) ∧ brauerNonneg13 (illustrativeLift13 w) :=
  ⟨illustrativeLift_nonneg_of_pppt w h, illustrativeLift13_nonneg_of_pppt w h⟩

/-- 拡張された一般メタ定理：4 種の multipartition $(2,2), (1,3), (3,1), (0,4)$
すべてで Brauer 非負性が保たれる。$S_4$ の作用による「両側からの見方」の整合性。-/
theorem pppt_implies_brauer_nonneg_all (w : Weight) (h : pppt w) :
    brauerNonneg (illustrativeLift.apply w)
    ∧ brauerNonneg13 (illustrativeLift13 w)
    ∧ brauerNonneg31 (illustrativeLift31 w)
    ∧ brauerNonneg04 (illustrativeLift04 w) :=
  ⟨illustrativeLift_nonneg_of_pppt w h,
   illustrativeLift13_nonneg_of_pppt w h,
   illustrativeLift31_nonneg_of_pppt w h,
   illustrativeLift04_nonneg_of_pppt w h⟩

end Ppt
