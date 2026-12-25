import Mathlib

namespace Ppt

@[simp] lemma rat_smul_complex (q : ℚ) (z : ℂ) :
    q • z = (q : ℂ) * z := by
  simpa using (Rat.smul_def (a := q) (x := z))

@[simp] lemma complex_smul_eq_mul (c z : ℂ) :
    c • z = c * z := by
  simpa using (smul_eq_mul (α := ℂ) (a := c) (a' := z))

end Ppt
