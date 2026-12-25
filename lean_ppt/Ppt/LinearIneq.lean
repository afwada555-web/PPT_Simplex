import Mathlib
import Ppt.Basic

namespace Ppt

/-- Linear forms for the 12|34 partition. -/
def f1 (w : Weight) : Rat := -15 * w.w22 + 4 * w.w31 + 24 * w.w4
def f2 (w : Weight) : Rat := 3 * w.w22 - 2 * w.w31 + 6 * w.w4
def f3 (w : Weight) : Rat := 5 * w.w22 + 2 * w.w31 + 2 * w.w4
def f4 (w : Weight) : Rat := 5 * w.w22 + 2 * w.w31 + 2 * w.w4 - 2
def f5 (w : Weight) : Rat := w.w22 + 2 * w.w31 + w.w4 - 1
def f6 (w : Weight) : Rat := -w.w22 - 4 * w.w31 - 4 * w.w4 + 4
def f7 (w : Weight) : Rat := -5 * w.w22 - 4 * w.w31 - 5 * w.w4 + 5

/-- Linear forms for the 1|234 partition. -/
def g1 (w : Weight) : Rat := -w.w31 + 9 * w.w4
def g2 (w : Weight) : Rat := w.w31 + w.w4
def g3 (w : Weight) : Rat :=
  ((5 : Rat) / 4) * w.w22 + ((2 : Rat) / 3) * w.w31 + ((1 : Rat) / 2) * w.w4 - ((1 : Rat) / 2)
def g4 (w : Weight) : Rat := -7 * w.w22 + 8 * w.w31 + 2 * w.w4 - 2
def g5 (w : Weight) : Rat := -w.w22 - w.w31 - w.w4 + 1
def g6 (w : Weight) : Rat := -5 * w.w22 - 8 * w.w31 - 10 * w.w4 + 10

lemma f4_eq_alt (w : Weight) (hsum : Weight.sum w = 1) :
    f4 w = (3 : Rat) * w.w22 - (2 : Rat) * w.w211 := by
  have hsum' : w.w4 + w.w31 + w.w22 + w.w211 = 1 := by simpa [Weight.sum] using hsum
  dsimp [f4]; linarith [hsum']

lemma g4_eq_alt (w : Weight) (hsum : Weight.sum w = 1) :
    g4 w = (6 : Rat) * w.w31 - (9 : Rat) * w.w22 - (2 : Rat) * w.w211 := by
  have hsum' : w.w4 + w.w31 + w.w22 + w.w211 = 1 := by simpa [Weight.sum] using hsum
  dsimp [g4]; linarith [hsum']

/-- Determinant constraints for the 13|24 partition. -/
def h1 (w : Weight) : Rat := (w.w22 + 2 * w.w31 + w.w4 - 1) ^ 2
def h2 (w : Weight) : Rat := (-15 * w.w22 + 4 * w.w31 + 24 * w.w4) ^ 2
def h3 (w : Weight) : Rat := (5 * w.w22 + 2 * w.w31 + 2 * w.w4) ^ 2
def h4 (w : Weight) : Rat := (5 * w.w22 + 2 * w.w31 + 2 * w.w4) * (5 * w.w22 + 2 * w.w31 + 2 * w.w4 - 2)
def h5 (w : Weight) : Rat := (5 * w.w22 + 4 * w.w31 + 5 * w.w4 - 5) ^ 2

lemma h4_eq_f3_mul_f4 (w : Weight) : h4 w = f3 w * f4 w := rfl

/-- All linear inequalities used for the Young-diagonal PPT polytope. -/
def pptIneqs (w : Weight) : Prop :=
  0 <= f1 w ∧ 0 <= f2 w ∧ 0 <= f3 w ∧ 0 <= f4 w ∧ 0 <= f5 w ∧ 0 <= f6 w ∧ 0 <= f7 w ∧
  0 <= g1 w ∧ 0 <= g2 w ∧ 0 <= g3 w ∧ 0 <= g4 w ∧ 0 <= g5 w ∧ 0 <= g6 w

/-- The PPPT polytope: simplex constraints plus the linear inequalities. -/
def pppt (w : Weight) : Prop :=
  Weight.sum w = 1 ∧ Weight.nonneg w ∧ pptIneqs w

lemma g2_nonneg_of_nonneg (w : Weight) (hn : Weight.nonneg w) : 0 <= g2 w := by
  rcases hn with ⟨hw4, hw31, _, _⟩; dsimp [g2]; linarith [hw4, hw31]

lemma f3_nonneg_of_nonneg (w : Weight) (hn : Weight.nonneg w) : 0 <= f3 w := by
  rcases hn with ⟨hw4, hw31, hw22, _⟩; dsimp [f3]; linarith [hw4, hw31, hw22]

lemma g5_eq_w211 (w : Weight) (hsum : Weight.sum w = 1) : g5 w = w.w211 := by
  have hsum' : w.w4 + w.w31 + w.w22 + w.w211 = 1 := by simpa [Weight.sum] using hsum
  dsimp [g5]; linarith [hsum']

lemma g5_nonneg_of_nonneg_sum (w : Weight) (hn : Weight.nonneg w) (hsum : Weight.sum w = 1) :
    0 <= g5 w := by
  rcases hn with ⟨_, _, _, hw211⟩
  have : g5 w = w.w211 := g5_eq_w211 w hsum
  linarith [this, hw211]

end Ppt
