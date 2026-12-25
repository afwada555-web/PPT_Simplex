import Mathlib
import Ppt.Basic
import Ppt.Atoms
import Ppt.Vertices
import Ppt.LinearIneq

namespace Ppt

/-! ## Biseparable Weight Definitions -/

/-- `BiseparableWeight w` states that the weight vector `w` lies in the convex hull of the
six atom weights (`atomWeight`). This is a **polytope** property on the Young simplex; it is
NOT the operator-level statement that the density matrix `ρ(w)` is biseparable. The operator-level
statement is proved separately, from a finite product-state decomposition of each Young projector:
see `young_simplex_bisep` in `QI4QutritYoungBisep.lean`. -/
inductive BiseparableWeight : Weight → Prop
  | atom (a : Atom) : BiseparableWeight (atomWeight a)
  | convex (a b : Rat) (w1 w2 : Weight)
      (ha : 0 <= a) (hb : 0 <= b) (hsum : a + b = 1)
      (h1 : BiseparableWeight w1) (h2 : BiseparableWeight w2) :
      BiseparableWeight (a • w1 + b • w2)

lemma wV1_bisep : BiseparableWeight wV1 := by
  have h12 :
      BiseparableWeight (((2 : Rat) / 9) • atomWeight Atom.psi22 +
        ((7 : Rat) / 9) • atomWeight Atom.psimix) := by
    refine BiseparableWeight.convex ((2 : Rat) / 9) ((7 : Rat) / 9) _ _ ?_ ?_ ?_
      (BiseparableWeight.atom Atom.psi22) (BiseparableWeight.atom Atom.psimix)
    · norm_num
    · norm_num
    · norm_num
  have hcomb :
      BiseparableWeight (((9 : Rat) / 10) • (((2 : Rat) / 9) • atomWeight Atom.psi22 +
        ((7 : Rat) / 9) • atomWeight Atom.psimix) +
        ((1 : Rat) / 10) • atomWeight Atom.product12Cross34) := by
    refine BiseparableWeight.convex ((9 : Rat) / 10) ((1 : Rat) / 10) _ _ ?_ ?_ ?_
      h12 (BiseparableWeight.atom Atom.product12Cross34)
    · norm_num
    · norm_num
    · norm_num
  have hw :
      wV1 =
        ((9 : Rat) / 10) • (((2 : Rat) / 9) • atomWeight Atom.psi22 +
          ((7 : Rat) / 9) • atomWeight Atom.psimix) +
        ((1 : Rat) / 10) • atomWeight Atom.product12Cross34 := by
    ext <;> norm_num [wV1, atomWeight]
  simpa [hw] using hcomb

lemma wV2_bisep : BiseparableWeight wV2 := by
  have h12 :
      BiseparableWeight (((7 : Rat) / 31) • atomWeight Atom.psi0 +
        ((24 : Rat) / 31) • atomWeight Atom.psi22) := by
    refine BiseparableWeight.convex ((7 : Rat) / 31) ((24 : Rat) / 31) _ _ ?_ ?_ ?_
      (BiseparableWeight.atom Atom.psi0) (BiseparableWeight.atom Atom.psi22)
    · norm_num
    · norm_num
    · norm_num
  have hcomb :
      BiseparableWeight (((31 : Rat) / 115) • (((7 : Rat) / 31) • atomWeight Atom.psi0 +
        ((24 : Rat) / 31) • atomWeight Atom.psi22) +
        ((84 : Rat) / 115) • atomWeight Atom.psimix) := by
    refine BiseparableWeight.convex ((31 : Rat) / 115) ((84 : Rat) / 115) _ _ ?_ ?_ ?_
      h12 (BiseparableWeight.atom Atom.psimix)
    · norm_num
    · norm_num
    · norm_num
  have hw :
      wV2 =
        ((31 : Rat) / 115) • (((7 : Rat) / 31) • atomWeight Atom.psi0 +
          ((24 : Rat) / 31) • atomWeight Atom.psi22) +
        ((84 : Rat) / 115) • atomWeight Atom.psimix := by
    ext <;> norm_num [wV2, atomWeight]
  simpa [hw] using hcomb

lemma wV3_bisep : BiseparableWeight wV3 := by
  have h12 :
      BiseparableWeight (((1 : Rat) / 5) • atomWeight Atom.psi0 +
        ((4 : Rat) / 5) • atomWeight Atom.psi22) := by
    refine BiseparableWeight.convex ((1 : Rat) / 5) ((4 : Rat) / 5) _ _ ?_ ?_ ?_
      (BiseparableWeight.atom Atom.psi0) (BiseparableWeight.atom Atom.psi22)
    · norm_num
    · norm_num
    · norm_num
  have hcomb :
      BiseparableWeight (((5 : Rat) / 14) • (((1 : Rat) / 5) • atomWeight Atom.psi0 +
        ((4 : Rat) / 5) • atomWeight Atom.psi22) +
        ((9 : Rat) / 14) • atomWeight Atom.antisym12Sym34) := by
    refine BiseparableWeight.convex ((5 : Rat) / 14) ((9 : Rat) / 14) _ _ ?_ ?_ ?_
      h12 (BiseparableWeight.atom Atom.antisym12Sym34)
    · norm_num
    · norm_num
    · norm_num
  have hw :
      wV3 =
        ((5 : Rat) / 14) • (((1 : Rat) / 5) • atomWeight Atom.psi0 +
          ((4 : Rat) / 5) • atomWeight Atom.psi22) +
        ((9 : Rat) / 14) • atomWeight Atom.antisym12Sym34 := by
    ext <;> norm_num [wV3, atomWeight]
  simpa [hw] using hcomb

lemma wV4_bisep : BiseparableWeight wV4 := by
  have h12 :
      BiseparableWeight (((3 : Rat) / 11) • atomWeight Atom.psi0 +
        ((8 : Rat) / 11) • atomWeight Atom.psi22) := by
    refine BiseparableWeight.convex ((3 : Rat) / 11) ((8 : Rat) / 11) _ _ ?_ ?_ ?_
      (BiseparableWeight.atom Atom.psi0) (BiseparableWeight.atom Atom.psi22)
    · norm_num
    · norm_num
    · norm_num
  have hcomb :
      BiseparableWeight (((11 : Rat) / 23) • (((3 : Rat) / 11) • atomWeight Atom.psi0 +
        ((8 : Rat) / 11) • atomWeight Atom.psi22) +
        ((12 : Rat) / 23) • atomWeight Atom.antisym12Sym34) := by
    refine BiseparableWeight.convex ((11 : Rat) / 23) ((12 : Rat) / 23) _ _ ?_ ?_ ?_
      h12 (BiseparableWeight.atom Atom.antisym12Sym34)
    · norm_num
    · norm_num
    · norm_num
  have hw :
      wV4 =
        ((11 : Rat) / 23) • (((3 : Rat) / 11) • atomWeight Atom.psi0 +
          ((8 : Rat) / 11) • atomWeight Atom.psi22) +
        ((12 : Rat) / 23) • atomWeight Atom.antisym12Sym34 := by
    ext <;> norm_num [wV4, atomWeight]
  simpa [hw] using hcomb

lemma wV5_bisep : BiseparableWeight wV5 := by
  have hw : wV5 = atomWeight Atom.basis0001 := by
    ext <;> norm_num [wV5, atomWeight]
  simpa [hw] using (BiseparableWeight.atom Atom.basis0001)

lemma wV6_bisep : BiseparableWeight wV6 := by
  have hw : wV6 = atomWeight Atom.psi0 := by
    ext <;> norm_num [wV6, atomWeight]
  simpa [hw] using (BiseparableWeight.atom Atom.psi0)

/-! ## PPPT ⊂ Biseparable -/

open scoped BigOperators

-- Affine forms that split PPPT into three tetrahedra:
-- {V1,V3,V4,V5}, {V1,V2,V4,V5}, {V2,V4,V5,V6}.
def t1 (w : Weight) : Rat :=
  ((28 : Rat) / 9) * w.w31 - ((28 : Rat) / 3) * w.w4 -
    ((7 : Rat) / 3) * w.w211 - ((7 : Rat) / 6) * w.w22

def t2 (w : Weight) : Rat :=
  w.w4 - ((1 : Rat) / 3) * w.w31 + ((1 : Rat) / 8) * w.w22 + ((1 : Rat) / 6) * w.w211

-- Raw barycentric coefficients for V4/V5 in case2/3; tied to f4/g4 nonnegativity.
def coeffV4Raw (w : Weight) : Rat :=
  ((23 : Rat) / 8) * w.w22 - ((23 : Rat) / 12) * w.w211

def coeffV5Raw (w : Weight) : Rat :=
  ((4 : Rat) / 3) * w.w31 - (2 : Rat) * w.w22 - ((4 : Rat) / 9) * w.w211

def vertexFinset : Finset Weight := {wV1, wV2, wV3, wV4, wV5, wV6}

def vertexSet : Set Weight := (vertexFinset : Set Weight)

lemma sum_fin4 {α} [AddCommMonoid α] (f : Fin 4 → α) :
    (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  simpa [FinVec.sum, add_assoc] using (FinVec.sum_eq (a := f)).symm

lemma mem_convexHull_of_fintype {s : Set Weight} {w : Weight}
    {ι : Type} [Fintype ι]
    (z : ι → Weight) (a : ι → Rat)
    (ha : ∀ i, 0 <= a i)
    (hsum : (∑ i, a i) = 1)
    (hz : ∀ i, z i ∈ s)
    (hw : (∑ i, a i • z i) = w) :
    w ∈ convexHull Rat s := by
  classical
  rw [convexHull_eq]
  refine ⟨ι, Finset.univ, a, z, ?_, ?_, ?_, ?_⟩
  · intro i _
    exact ha i
  · simp [hsum]
  · intro i _
    exact hz i
  · have hsum' : ∑ i ∈ (Finset.univ : Finset ι), a i = 1 := by
      simpa using hsum
    calc
      (Finset.univ : Finset ι).centerMass a z
          = ∑ i ∈ (Finset.univ : Finset ι), a i • z i := by
              simp [Finset.centerMass_eq_of_sum_1, hsum']
      _ = ∑ i, a i • z i := by simp
      _ = w := hw

lemma coeffV4Raw_eq_f4 (w : Weight) (hsum : Weight.sum w = 1) :
    coeffV4Raw w = ((23 : Rat) / 24) * f4 w := by
  calc
    coeffV4Raw w = ((23 : Rat) / 24) * ((3 : Rat) * w.w22 - (2 : Rat) * w.w211) := by
      dsimp [coeffV4Raw]
      ring
    _ = ((23 : Rat) / 24) * f4 w := by
      simp [f4_eq_alt w hsum]

lemma coeffV5Raw_eq_g4 (w : Weight) (hsum : Weight.sum w = 1) :
    coeffV5Raw w = ((2 : Rat) / 9) * g4 w := by
  calc
    coeffV5Raw w =
        ((2 : Rat) / 9) * ((6 : Rat) * w.w31 - (9 : Rat) * w.w22 - (2 : Rat) * w.w211) := by
      dsimp [coeffV5Raw]
      ring
    _ = ((2 : Rat) / 9) * g4 w := by
      simp [g4_eq_alt w hsum]

-- Barycentric decompositions for the tetrahedra (checked by `ring`).
lemma case1_decomp (w : Weight) :
    (((10 : Rat) / 3) * w.w211) • wV1 + (t1 w) • wV3 +
      (((23 : Rat) / 18) * f2 w) • wV4 + (((1 : Rat) / 9) * f1 w) • wV5 = w := by
  ext <;> simp [t1, f1, f2, wV1, wV3, wV4, wV5] <;> ring

lemma case2_decomp (w : Weight) :
    ((-40 : Rat) * t2 w) • wV1 + ((-(115 : Rat) / 28) * t1 w) • wV2 +
      (coeffV4Raw w) • wV4 + (((1 : Rat) / 9) * f1 w) • wV5 = w := by
  ext <;> simp [t1, t2, f1, coeffV4Raw, wV1, wV2, wV4, wV5] <;> ring

lemma case3_decomp (w : Weight) :
    (((115 : Rat) / 36) * w.w211) • wV2 + (coeffV4Raw w) • wV4 +
      (coeffV5Raw w) • wV5 + (t2 w) • wV6 = w := by
  ext <;> simp [t2, coeffV4Raw, coeffV5Raw, wV2, wV4, wV5, wV6] <;> ring

lemma pppt_convex_vertices (w : Weight) (h : pppt w) :
    w ∈ convexHull Rat vertexSet := by
  rcases h with ⟨hsum, hnonneg, hppt⟩
  rcases hnonneg with ⟨_, _, _, hw211⟩
  rcases hppt with
    ⟨hf1, hf2, _, hf4, _, _, _, _, _, _, hg4, _, _⟩
  by_cases ht1 : 0 <= t1 w
  · let a1 : Rat := ((10 : Rat) / 3) * w.w211
    let a3 : Rat := t1 w
    let a4 : Rat := ((23 : Rat) / 18) * f2 w
    let a5 : Rat := ((1 : Rat) / 9) * f1 w
    let a : Fin 4 → Rat := ![a1, a3, a4, a5]
    let z : Fin 4 → Weight := ![wV1, wV3, wV4, wV5]
    have ha : ∀ i, 0 <= a i := by
      intro i
      fin_cases i
      · have hpos : 0 <= ((10 : Rat) / 3) := by norm_num
        have : 0 <= ((10 : Rat) / 3) * w.w211 := mul_nonneg hpos hw211
        simpa [a, a1] using this
      · simpa [a, a3] using ht1
      · have hpos : 0 <= ((23 : Rat) / 18) := by norm_num
        have : 0 <= ((23 : Rat) / 18) * f2 w := mul_nonneg hpos hf2
        simpa [a, a4] using this
      · have hpos : 0 <= ((1 : Rat) / 9) := by norm_num
        have : 0 <= ((1 : Rat) / 9) * f1 w := mul_nonneg hpos hf1
        simpa [a, a5] using this
    have hsum_a : (∑ i, a i) = 1 := by
      have hsum_a' : (∑ i, a i) = Weight.sum w := by
        simp [sum_fin4, a, a1, a3, a4, a5, t1, f1, f2, Weight.sum]
        ring
      simpa [hsum] using hsum_a'
    have hz : ∀ i, z i ∈ vertexSet := by
      intro i
      fin_cases i <;> simp [z, vertexSet, vertexFinset]
    have hw : (∑ i, a i • z i) = w := by
      simpa [sum_fin4, a, z, a1, a3, a4, a5] using (case1_decomp w)
    exact mem_convexHull_of_fintype z a ha hsum_a hz hw
  · have ht1' : t1 w <= 0 := le_of_lt (lt_of_not_ge ht1)
    by_cases ht2 : 0 <= t2 w
    · let c2 : Rat := ((115 : Rat) / 36) * w.w211
      let c4 : Rat := coeffV4Raw w
      let c5 : Rat := coeffV5Raw w
      let c6 : Rat := t2 w
      let a : Fin 4 → Rat := ![c2, c4, c5, c6]
      let z : Fin 4 → Weight := ![wV2, wV4, wV5, wV6]
      have hc4 : 0 <= c4 := by
        have hcoeff := coeffV4Raw_eq_f4 w hsum
        have hpos : 0 <= ((23 : Rat) / 24) := by norm_num
        have : 0 <= ((23 : Rat) / 24) * f4 w := mul_nonneg hpos hf4
        simpa [c4, hcoeff] using this
      have hc5 : 0 <= c5 := by
        have hcoeff := coeffV5Raw_eq_g4 w hsum
        have hpos : 0 <= ((2 : Rat) / 9) := by norm_num
        have : 0 <= ((2 : Rat) / 9) * g4 w := mul_nonneg hpos hg4
        simpa [c5, hcoeff] using this
      have ha : ∀ i, 0 <= a i := by
        intro i
        fin_cases i
        · have hpos : 0 <= ((115 : Rat) / 36) := by norm_num
          have : 0 <= ((115 : Rat) / 36) * w.w211 := mul_nonneg hpos hw211
          simpa [a, c2] using this
        · simpa [a, c4] using hc4
        · simpa [a, c5] using hc5
        · simpa [a, c6] using ht2
      have hsum_a : (∑ i, a i) = 1 := by
        have hsum_a' : (∑ i, a i) = Weight.sum w := by
          simp [sum_fin4, a, c2, c4, c5, c6, coeffV4Raw, coeffV5Raw, t2, Weight.sum]
          ring
        simpa [hsum] using hsum_a'
      have hz : ∀ i, z i ∈ vertexSet := by
        intro i
        fin_cases i <;> simp [z, vertexSet, vertexFinset]
      have hw : (∑ i, a i • z i) = w := by
        simpa [sum_fin4, a, z, c2, c4, c5, c6] using (case3_decomp w)
      exact mem_convexHull_of_fintype z a ha hsum_a hz hw
    · have ht2' : t2 w <= 0 := le_of_lt (lt_of_not_ge ht2)
      let b1 : Rat := (-40 : Rat) * t2 w
      let b2 : Rat := (-(115 : Rat) / 28) * t1 w
      let b4 : Rat := coeffV4Raw w
      let b5 : Rat := ((1 : Rat) / 9) * f1 w
      let a : Fin 4 → Rat := ![b1, b2, b4, b5]
      let z : Fin 4 → Weight := ![wV1, wV2, wV4, wV5]
      have hb4 : 0 <= b4 := by
        have hcoeff := coeffV4Raw_eq_f4 w hsum
        have hpos : 0 <= ((23 : Rat) / 24) := by norm_num
        have : 0 <= ((23 : Rat) / 24) * f4 w := mul_nonneg hpos hf4
        simpa [b4, hcoeff] using this
      have ha : ∀ i, 0 <= a i := by
        intro i
        fin_cases i
        · have hb1 : 0 <= b1 := by
            dsimp [b1]
            linarith [ht2']
          simpa [a, b1] using hb1
        · have hb2 : 0 <= b2 := by
            dsimp [b2]
            linarith [ht1']
          simpa [a, b2] using hb2
        · simpa [a, b4] using hb4
        · have hpos : 0 <= ((1 : Rat) / 9) := by norm_num
          have : 0 <= ((1 : Rat) / 9) * f1 w := mul_nonneg hpos hf1
          simpa [a, b5] using this
      have hsum_a : (∑ i, a i) = 1 := by
        have hsum_a' : (∑ i, a i) = Weight.sum w := by
          simp [sum_fin4, a, b1, b2, b4, b5, t1, t2, coeffV4Raw, f1, Weight.sum]
          ring
        simpa [hsum] using hsum_a'
      have hz : ∀ i, z i ∈ vertexSet := by
        intro i
        fin_cases i <;> simp [z, vertexSet, vertexFinset]
      have hw : (∑ i, a i • z i) = w := by
        simpa [sum_fin4, a, z, b1, b2, b4, b5] using (case2_decomp w)
      exact mem_convexHull_of_fintype z a ha hsum_a hz hw

def biseparableSet : Set Weight := { w | BiseparableWeight w }

lemma biseparable_convex : Convex Rat biseparableSet := by
  intro x hx y hy a b ha hb hsum
  exact BiseparableWeight.convex a b x y ha hb hsum hx hy

lemma vertexSet_subset_biseparable : vertexSet ⊆ biseparableSet := by
  intro w hw
  simp [vertexSet, vertexFinset, biseparableSet] at hw ⊢
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact wV1_bisep
  · exact wV2_bisep
  · exact wV3_bisep
  · exact wV4_bisep
  · exact wV5_bisep
  · exact wV6_bisep

theorem pppt_subset_bisep (w : Weight) (h : pppt w) : BiseparableWeight w := by
  have hwHull : w ∈ convexHull Rat vertexSet := pppt_convex_vertices w h
  have hsubset : convexHull Rat vertexSet ⊆ biseparableSet :=
    convexHull_min vertexSet_subset_biseparable biseparable_convex
  exact hsubset hwHull

end Ppt
