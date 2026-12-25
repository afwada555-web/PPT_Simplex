import Ppt.QI4Qutrit

namespace Ppt

open scoped BigOperators

/-! ## Cached Computations for QI4Qutrit -/

set_option maxHeartbeats 2000000

/-! ## Permuted 2|2 Cuts -/

abbrev Pair₃ := Fin 3 × Fin 3
abbrev LR₂ := Pair₃ × Pair₃

def swapPair₃ : Pair₃ ≃ Pair₃ := Equiv.prodComm _ _
def swapLR₂ : LR₂ ≃ LR₂ := Equiv.prodComm _ _

def equivLR_basic (swapLR swapL swapR : Bool) : LR₂ ≃ LR₂ :=
  let eL : Pair₃ ≃ Pair₃ := if swapL then swapPair₃ else Equiv.refl _
  let eR : Pair₃ ≃ Pair₃ := if swapR then swapPair₃ else Equiv.refl _
  let e : LR₂ ≃ LR₂ := Equiv.prodCongr eL eR
  if swapLR then (swapLR₂).trans e else e

def leftPair0 (σ : S4) : Fin 4 :=
  if _ : σ 0 = 0 ∨ σ 1 = 0 then σ 0 else σ 2

def leftPair1 (σ : S4) : Fin 4 :=
  if _ : σ 0 = 0 ∨ σ 1 = 0 then σ 1 else σ 3

def rightPair0 (σ : S4) : Fin 4 :=
  if _ : σ 0 = 0 ∨ σ 1 = 0 then σ 2 else σ 0

def rightPair1 (σ : S4) : Fin 4 :=
  if _ : σ 0 = 0 ∨ σ 1 = 0 then σ 3 else σ 1

def otherWith0 (a b : Fin 4) : Fin 4 := if a = 0 then b else a

def permuteTwoTwo (σ : S4) : Bipartition4₃ :=
  let o := otherWith0 (leftPair0 σ) (leftPair1 σ)
  if _ : o = 1 then Bipartition4₃.p12_34
  else if _ : o = 2 then Bipartition4₃.p13_24
  else Bipartition4₃.p14_23

lemma permuteTwoTwo_is_twoTwo (σ : S4) :
    permuteTwoTwo σ = Bipartition4₃.p12_34 ∨
    permuteTwoTwo σ = Bipartition4₃.p13_24 ∨
    permuteTwoTwo σ = Bipartition4₃.p14_23 := by
  by_cases h1 : otherWith0 (leftPair0 σ) (leftPair1 σ) = 1
  · left
    simp [permuteTwoTwo, h1]
  · by_cases h2 : otherWith0 (leftPair0 σ) (leftPair1 σ) = 2
    · right; left
      simp [permuteTwoTwo, h1, h2]
    · right; right
      simp [permuteTwoTwo, h1, h2]

def equivLR_perm (σ : S4) :
    (Left₃ (permuteTwoTwo σ) × Right₃ (permuteTwoTwo σ)) ≃ LR₂ := by
  classical
  by_cases h1 : otherWith0 (leftPair0 σ) (leftPair1 σ) = 1
  · simpa [permuteTwoTwo, h1] using (Equiv.refl LR₂)
  · by_cases h2 : otherWith0 (leftPair0 σ) (leftPair1 σ) = 2
    · simpa [permuteTwoTwo, h1, h2] using (Equiv.refl LR₂)
    · simpa [permuteTwoTwo, h1, h2] using (Equiv.refl LR₂)

def swapLR (σ : S4) : Bool :=
  decide (σ 0 ≠ 0 ∧ σ 1 ≠ 0)

def leftSwap (σ : S4) : Bool :=
  decide (leftPair0 σ ≠ 0)

def rightFirst : Bipartition4₃ → Fin 4
  | Bipartition4₃.p12_34 => 2
  | Bipartition4₃.p13_24 => 1
  | Bipartition4₃.p14_23 => 1
  | _ => 0

def rightSwap (σ : S4) : Bool :=
  decide (rightPair0 σ ≠ rightFirst (permuteTwoTwo σ))

def equivLR (σ : S4) : LR₂ ≃ LR₂ :=
  equivLR_basic (swapLR σ) (leftSwap σ) (rightSwap σ)

end Ppt
