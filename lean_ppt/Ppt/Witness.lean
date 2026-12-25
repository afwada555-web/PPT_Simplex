import Mathlib
import Ppt.Basic
import Ppt.Vertices

namespace Ppt

/-- Swap-sum expectation as a linear form in the Young weights. -/
def swapValue (w : Weight) : Rat := 6 * w.w4 + 2 * w.w31 - 2 * w.w211

def swapWitness (w : Weight) : Rat := swapValue w - 2 / 3

lemma swapValue_wV2 : swapValue wV2 = 66 / 115 := by norm_num [swapValue, wV2]
lemma swapValue_wV2_lt : swapValue wV2 < 2 / 3 := by norm_num [swapValue, wV2]
lemma swapWitness_wV2 : swapWitness wV2 = (-32 : Rat) / 345 := by norm_num [swapWitness, swapValue, wV2]

/--
Assumptions for the swap-witness argument on the Young-diagonal slice.
The analytic lower bound is isolated here for later formal proof.
-/
structure SwapAssumptions where
  FullySeparable : Weight → Prop
  swapLowerBound : ∀ w, FullySeparable w → (2 : Rat) / 3 <= swapValue w

lemma not_fully_separable_wV2 (A : SwapAssumptions) : ¬ A.FullySeparable wV2 := by
  intro hsep
  have hbound := A.swapLowerBound wV2 hsep
  have hlt : swapValue wV2 < (2 : Rat) / 3 := swapValue_wV2_lt
  exact (not_le_of_lt hlt) hbound

end Ppt
