import Ppt.YoungAlgebra
import Ppt.BisepCone

/-!
# Every normalized Young projector is biseparable (no Haar measure)

For each shape `λ` there is a finite list of integer product vectors `ψ_A = f_A ⊗ g_A`
(each across a cut) and positive integers `c_A` with

  `P_λ = (1/D_λ) Σ_A c_A T(|ψ_A⟩⟨ψ_A|)`,

where `T` keeps the entries `(i,j)` with equal occupation numbers.  `T` is the average over
the `5³` phase matrices `u_k^{⊗4}` (`phase_average`), hence maps product vectors into the
biseparable cone (`bisepCone_torus`).  With `𝟙 = e₀+e₁+e₂`:

* `[4]`   (`D = 432`): `v^{⊗4}` with `v = e_a` (108), `e_a+e_b` (27), `𝟙` (12), `𝟙+e_a` (1);
* `[3,1]` (`D = 32`): `(w∧v) ⊗ (w⊗w)` with `(w,v) = (𝟙,e_a)` (1), `(e_a+e_b,e_c)` (1),
  `(e_a+e_b,e_a)` (2), `(e_a,𝟙)` (3), placed on the six ordered pairs of a `2|2` cut;
* `[2,2]` (`D = 12`): `(𝟙∧e_a) ⊗ (𝟙∧e_a)` (1), on the three `2|2` cuts;
* `[2,1,1]` (`D = 8`): `e_a ⊗ ε` (1), on the four `1|3` cuts.

The identities are integer identities on index pairs, checked by the kernel.
-/

namespace Ppt

open scoped BigOperators ComplexOrder Matrix

/-- Integer vector in `ℤ³`. -/
def v3 (x y z : ℤ) : Fin 3 → ℤ
  | 0 => x
  | 1 => y
  | 2 => z

/-- `w ∧ v = w ⊗ v - v ⊗ w`. -/
def wedge (w v : Fin 3 → ℤ) (x : Fin 3 × Fin 3) : ℤ := w x.1 * v x.2 - v x.1 * w x.2

/-- `w ⊗ w`. -/
def sq (w : Fin 3 → ℤ) (x : Fin 3 × Fin 3) : ℤ := w x.1 * w x.2

/-- Levi-Civita tensor on three qutrits. -/
def eps3 (x : Fin 3 × Fin 3 × Fin 3) : ℤ :=
  wedge (v3 1 0 0) (v3 0 1 0) (x.1, x.2.1) * v3 0 0 1 x.2.2 +
  wedge (v3 0 1 0) (v3 0 0 1) (x.1, x.2.1) * v3 1 0 0 x.2.2 +
  wedge (v3 0 0 1) (v3 1 0 0) (x.1, x.2.1) * v3 0 1 0 x.2.2

/-- An integer product vector across a cut with a positive integer coefficient. -/
structure ProdAtom where
  p : Bipartition4₃
  f : Left₃ p → ℤ
  g : Right₃ p → ℤ
  c : ℕ

/-- Components of the product vector. -/
def ProdAtom.val (A : ProdAtom) (i : Idx4₃) : ℤ :=
  A.f (equivOfPartition₃ A.p i).1 * A.g (equivOfPartition₃ A.p i).2

def certY4 : List ProdAtom := [
  ⟨.p12_34, sq (v3 1 0 0), sq (v3 1 0 0), 108⟩,
  ⟨.p12_34, sq (v3 0 1 0), sq (v3 0 1 0), 108⟩,
  ⟨.p12_34, sq (v3 0 0 1), sq (v3 0 0 1), 108⟩,
  ⟨.p12_34, sq (v3 1 1 0), sq (v3 1 1 0), 27⟩,
  ⟨.p12_34, sq (v3 1 0 1), sq (v3 1 0 1), 27⟩,
  ⟨.p12_34, sq (v3 0 1 1), sq (v3 0 1 1), 27⟩,
  ⟨.p12_34, sq (v3 1 1 1), sq (v3 1 1 1), 12⟩,
  ⟨.p12_34, sq (v3 2 1 1), sq (v3 2 1 1), 1⟩,
  ⟨.p12_34, sq (v3 1 2 1), sq (v3 1 2 1), 1⟩,
  ⟨.p12_34, sq (v3 1 1 2), sq (v3 1 1 2), 1⟩]

def certY31 : List ProdAtom := [
  ⟨.p12_34, wedge (v3 1 1 1) (v3 1 0 0), sq (v3 1 1 1), 1⟩,
  ⟨.p12_34, sq (v3 1 1 1), wedge (v3 1 1 1) (v3 1 0 0), 1⟩,
  ⟨.p13_24, wedge (v3 1 1 1) (v3 1 0 0), sq (v3 1 1 1), 1⟩,
  ⟨.p13_24, sq (v3 1 1 1), wedge (v3 1 1 1) (v3 1 0 0), 1⟩,
  ⟨.p14_23, wedge (v3 1 1 1) (v3 1 0 0), sq (v3 1 1 1), 1⟩,
  ⟨.p14_23, sq (v3 1 1 1), wedge (v3 1 1 1) (v3 1 0 0), 1⟩,
  ⟨.p12_34, wedge (v3 1 1 1) (v3 0 1 0), sq (v3 1 1 1), 1⟩,
  ⟨.p12_34, sq (v3 1 1 1), wedge (v3 1 1 1) (v3 0 1 0), 1⟩,
  ⟨.p13_24, wedge (v3 1 1 1) (v3 0 1 0), sq (v3 1 1 1), 1⟩,
  ⟨.p13_24, sq (v3 1 1 1), wedge (v3 1 1 1) (v3 0 1 0), 1⟩,
  ⟨.p14_23, wedge (v3 1 1 1) (v3 0 1 0), sq (v3 1 1 1), 1⟩,
  ⟨.p14_23, sq (v3 1 1 1), wedge (v3 1 1 1) (v3 0 1 0), 1⟩,
  ⟨.p12_34, wedge (v3 1 1 1) (v3 0 0 1), sq (v3 1 1 1), 1⟩,
  ⟨.p12_34, sq (v3 1 1 1), wedge (v3 1 1 1) (v3 0 0 1), 1⟩,
  ⟨.p13_24, wedge (v3 1 1 1) (v3 0 0 1), sq (v3 1 1 1), 1⟩,
  ⟨.p13_24, sq (v3 1 1 1), wedge (v3 1 1 1) (v3 0 0 1), 1⟩,
  ⟨.p14_23, wedge (v3 1 1 1) (v3 0 0 1), sq (v3 1 1 1), 1⟩,
  ⟨.p14_23, sq (v3 1 1 1), wedge (v3 1 1 1) (v3 0 0 1), 1⟩,
  ⟨.p12_34, wedge (v3 1 1 0) (v3 0 0 1), sq (v3 1 1 0), 1⟩,
  ⟨.p12_34, sq (v3 1 1 0), wedge (v3 1 1 0) (v3 0 0 1), 1⟩,
  ⟨.p13_24, wedge (v3 1 1 0) (v3 0 0 1), sq (v3 1 1 0), 1⟩,
  ⟨.p13_24, sq (v3 1 1 0), wedge (v3 1 1 0) (v3 0 0 1), 1⟩,
  ⟨.p14_23, wedge (v3 1 1 0) (v3 0 0 1), sq (v3 1 1 0), 1⟩,
  ⟨.p14_23, sq (v3 1 1 0), wedge (v3 1 1 0) (v3 0 0 1), 1⟩,
  ⟨.p12_34, wedge (v3 1 0 1) (v3 0 1 0), sq (v3 1 0 1), 1⟩,
  ⟨.p12_34, sq (v3 1 0 1), wedge (v3 1 0 1) (v3 0 1 0), 1⟩,
  ⟨.p13_24, wedge (v3 1 0 1) (v3 0 1 0), sq (v3 1 0 1), 1⟩,
  ⟨.p13_24, sq (v3 1 0 1), wedge (v3 1 0 1) (v3 0 1 0), 1⟩,
  ⟨.p14_23, wedge (v3 1 0 1) (v3 0 1 0), sq (v3 1 0 1), 1⟩,
  ⟨.p14_23, sq (v3 1 0 1), wedge (v3 1 0 1) (v3 0 1 0), 1⟩,
  ⟨.p12_34, wedge (v3 0 1 1) (v3 1 0 0), sq (v3 0 1 1), 1⟩,
  ⟨.p12_34, sq (v3 0 1 1), wedge (v3 0 1 1) (v3 1 0 0), 1⟩,
  ⟨.p13_24, wedge (v3 0 1 1) (v3 1 0 0), sq (v3 0 1 1), 1⟩,
  ⟨.p13_24, sq (v3 0 1 1), wedge (v3 0 1 1) (v3 1 0 0), 1⟩,
  ⟨.p14_23, wedge (v3 0 1 1) (v3 1 0 0), sq (v3 0 1 1), 1⟩,
  ⟨.p14_23, sq (v3 0 1 1), wedge (v3 0 1 1) (v3 1 0 0), 1⟩,
  ⟨.p12_34, wedge (v3 1 1 0) (v3 1 0 0), sq (v3 1 1 0), 2⟩,
  ⟨.p12_34, sq (v3 1 1 0), wedge (v3 1 1 0) (v3 1 0 0), 2⟩,
  ⟨.p13_24, wedge (v3 1 1 0) (v3 1 0 0), sq (v3 1 1 0), 2⟩,
  ⟨.p13_24, sq (v3 1 1 0), wedge (v3 1 1 0) (v3 1 0 0), 2⟩,
  ⟨.p14_23, wedge (v3 1 1 0) (v3 1 0 0), sq (v3 1 1 0), 2⟩,
  ⟨.p14_23, sq (v3 1 1 0), wedge (v3 1 1 0) (v3 1 0 0), 2⟩,
  ⟨.p12_34, wedge (v3 1 0 1) (v3 1 0 0), sq (v3 1 0 1), 2⟩,
  ⟨.p12_34, sq (v3 1 0 1), wedge (v3 1 0 1) (v3 1 0 0), 2⟩,
  ⟨.p13_24, wedge (v3 1 0 1) (v3 1 0 0), sq (v3 1 0 1), 2⟩,
  ⟨.p13_24, sq (v3 1 0 1), wedge (v3 1 0 1) (v3 1 0 0), 2⟩,
  ⟨.p14_23, wedge (v3 1 0 1) (v3 1 0 0), sq (v3 1 0 1), 2⟩,
  ⟨.p14_23, sq (v3 1 0 1), wedge (v3 1 0 1) (v3 1 0 0), 2⟩,
  ⟨.p12_34, wedge (v3 0 1 1) (v3 0 1 0), sq (v3 0 1 1), 2⟩,
  ⟨.p12_34, sq (v3 0 1 1), wedge (v3 0 1 1) (v3 0 1 0), 2⟩,
  ⟨.p13_24, wedge (v3 0 1 1) (v3 0 1 0), sq (v3 0 1 1), 2⟩,
  ⟨.p13_24, sq (v3 0 1 1), wedge (v3 0 1 1) (v3 0 1 0), 2⟩,
  ⟨.p14_23, wedge (v3 0 1 1) (v3 0 1 0), sq (v3 0 1 1), 2⟩,
  ⟨.p14_23, sq (v3 0 1 1), wedge (v3 0 1 1) (v3 0 1 0), 2⟩,
  ⟨.p12_34, wedge (v3 1 0 0) (v3 1 1 1), sq (v3 1 0 0), 3⟩,
  ⟨.p12_34, sq (v3 1 0 0), wedge (v3 1 0 0) (v3 1 1 1), 3⟩,
  ⟨.p13_24, wedge (v3 1 0 0) (v3 1 1 1), sq (v3 1 0 0), 3⟩,
  ⟨.p13_24, sq (v3 1 0 0), wedge (v3 1 0 0) (v3 1 1 1), 3⟩,
  ⟨.p14_23, wedge (v3 1 0 0) (v3 1 1 1), sq (v3 1 0 0), 3⟩,
  ⟨.p14_23, sq (v3 1 0 0), wedge (v3 1 0 0) (v3 1 1 1), 3⟩,
  ⟨.p12_34, wedge (v3 0 1 0) (v3 1 1 1), sq (v3 0 1 0), 3⟩,
  ⟨.p12_34, sq (v3 0 1 0), wedge (v3 0 1 0) (v3 1 1 1), 3⟩,
  ⟨.p13_24, wedge (v3 0 1 0) (v3 1 1 1), sq (v3 0 1 0), 3⟩,
  ⟨.p13_24, sq (v3 0 1 0), wedge (v3 0 1 0) (v3 1 1 1), 3⟩,
  ⟨.p14_23, wedge (v3 0 1 0) (v3 1 1 1), sq (v3 0 1 0), 3⟩,
  ⟨.p14_23, sq (v3 0 1 0), wedge (v3 0 1 0) (v3 1 1 1), 3⟩,
  ⟨.p12_34, wedge (v3 0 0 1) (v3 1 1 1), sq (v3 0 0 1), 3⟩,
  ⟨.p12_34, sq (v3 0 0 1), wedge (v3 0 0 1) (v3 1 1 1), 3⟩,
  ⟨.p13_24, wedge (v3 0 0 1) (v3 1 1 1), sq (v3 0 0 1), 3⟩,
  ⟨.p13_24, sq (v3 0 0 1), wedge (v3 0 0 1) (v3 1 1 1), 3⟩,
  ⟨.p14_23, wedge (v3 0 0 1) (v3 1 1 1), sq (v3 0 0 1), 3⟩,
  ⟨.p14_23, sq (v3 0 0 1), wedge (v3 0 0 1) (v3 1 1 1), 3⟩]

def certY22 : List ProdAtom := [
  ⟨.p12_34, wedge (v3 1 1 1) (v3 1 0 0), wedge (v3 1 1 1) (v3 1 0 0), 1⟩,
  ⟨.p13_24, wedge (v3 1 1 1) (v3 1 0 0), wedge (v3 1 1 1) (v3 1 0 0), 1⟩,
  ⟨.p14_23, wedge (v3 1 1 1) (v3 1 0 0), wedge (v3 1 1 1) (v3 1 0 0), 1⟩,
  ⟨.p12_34, wedge (v3 1 1 1) (v3 0 1 0), wedge (v3 1 1 1) (v3 0 1 0), 1⟩,
  ⟨.p13_24, wedge (v3 1 1 1) (v3 0 1 0), wedge (v3 1 1 1) (v3 0 1 0), 1⟩,
  ⟨.p14_23, wedge (v3 1 1 1) (v3 0 1 0), wedge (v3 1 1 1) (v3 0 1 0), 1⟩,
  ⟨.p12_34, wedge (v3 1 1 1) (v3 0 0 1), wedge (v3 1 1 1) (v3 0 0 1), 1⟩,
  ⟨.p13_24, wedge (v3 1 1 1) (v3 0 0 1), wedge (v3 1 1 1) (v3 0 0 1), 1⟩,
  ⟨.p14_23, wedge (v3 1 1 1) (v3 0 0 1), wedge (v3 1 1 1) (v3 0 0 1), 1⟩]

def certY211 : List ProdAtom := [
  ⟨.p1_234, v3 1 0 0, eps3, 1⟩,
  ⟨.p2_134, v3 1 0 0, eps3, 1⟩,
  ⟨.p3_124, v3 1 0 0, eps3, 1⟩,
  ⟨.p4_123, v3 1 0 0, eps3, 1⟩,
  ⟨.p1_234, v3 0 1 0, eps3, 1⟩,
  ⟨.p2_134, v3 0 1 0, eps3, 1⟩,
  ⟨.p3_124, v3 0 1 0, eps3, 1⟩,
  ⟨.p4_123, v3 0 1 0, eps3, 1⟩,
  ⟨.p1_234, v3 0 0 1, eps3, 1⟩,
  ⟨.p2_134, v3 0 0 1, eps3, 1⟩,
  ⟨.p3_124, v3 0 0 1, eps3, 1⟩,
  ⟨.p4_123, v3 0 0 1, eps3, 1⟩]

def cert : YoungShape4 → List ProdAtom
  | YoungShape4.y4 => certY4
  | YoungShape4.y31 => certY31
  | YoungShape4.y22 => certY22
  | YoungShape4.y211 => certY211

/-- Common denominator `D_λ`. -/
def certDen : YoungShape4 → ℕ
  | YoungShape4.y4 => 432
  | YoungShape4.y31 => 32
  | YoungShape4.y22 => 12
  | YoungShape4.y211 => 8

/-- `Σ_A c_A T(|ψ_A⟩⟨ψ_A|)` as an integer matrix. -/
def certEntry (l : List ProdAtom) (i j : Idx4₃) : ℤ :=
  if sameOcc i j then (l.map fun A => (A.c : ℤ) * (A.val i * A.val j)).sum else 0

/-! ### Kernel-checked integer identities

Only the 639 index pairs with equal occupation numbers are compared; all other entries of both
sides vanish (`youngEntryZ_eq_zero`, definition of `certEntry`). -/

lemma cert_y4 : ∀ i j : Idx4₃, sameOcc i j →
    (432 : ℤ) * youngEntryZ YoungShape4.y4 i j = 24 * certEntry certY4 i j := by
  kernel_decide

lemma cert_y31 : ∀ i j : Idx4₃, sameOcc i j →
    (32 : ℤ) * youngEntryZ YoungShape4.y31 i j = 24 * certEntry certY31 i j := by
  kernel_decide

lemma cert_y22 : ∀ i j : Idx4₃, sameOcc i j →
    (12 : ℤ) * youngEntryZ YoungShape4.y22 i j = 24 * certEntry certY22 i j := by
  kernel_decide

lemma cert_y211 : ∀ i j : Idx4₃, sameOcc i j →
    (8 : ℤ) * youngEntryZ YoungShape4.y211 i j = 24 * certEntry certY211 i j := by
  kernel_decide

/-- A permutation of the tensor factors preserves occupation numbers. -/
lemma sameOcc_permute (σ : S4) (i : Idx4₃) : sameOcc i (permuteIdx4₃ σ i) := by
  intro a
  have h : ∀ i : Idx4₃, occ a i = ∑ t : Fin 4, if idx4₃_get i t = a then 1 else 0 := by
    rintro ⟨x, y, z, w⟩
    rw [Fin.sum_univ_four]
    rfl
  rw [h, h]
  refine (Fintype.sum_equiv σ⁻¹ _ _ fun t => ?_).symm
  simp [permuteIdx4₃, permuteFun, idx4₃_equiv, idx4₃_get_mk]

lemma youngEntryZ_eq_zero (s : YoungShape4) {i j : Idx4₃} (h : ¬ sameOcc i j) :
    youngEntryZ s i j = 0 := by
  have h0 : ∀ σ : S4, permuteIdx4₃ σ i ≠ j := by
    rintro σ rfl; exact h (sameOcc_permute σ i)
  simp [youngEntryZ, h0]

lemma cert_identity (s : YoungShape4) (i j : Idx4₃) :
    (certDen s : ℤ) * youngEntryZ s i j = 24 * certEntry (cert s) i j := by
  by_cases h : sameOcc i j
  · cases s
    · exact cert_y4 i j h
    · exact cert_y31 i j h
    · exact cert_y22 i j h
    · exact cert_y211 i j h
  · simp [youngEntryZ_eq_zero s h, certEntry, h]

noncomputable section

/-- `T(|ψ_A⟩⟨ψ_A|)` as a complex matrix. -/
def ProdAtom.torus (A : ProdAtom) : QState4₃ :=
  Matrix.of fun i j => if sameOcc i j then ((A.val i * A.val j : ℤ) : ℂ) else 0

lemma ProdAtom.torus_cone (A : ProdAtom) : BisepCone A.torus := by
  have h := bisepCone_torus A.p (fun x => (A.f x : ℂ)) (fun y => (A.g y : ℂ))
  convert h using 1
  ext i j
  simp only [ProdAtom.torus, ProdAtom.val, cutProd, Matrix.of_apply]
  split_ifs
  · push_cast; simp
  · rfl

/-- The finite product decomposition of the Young projector `P_λ`. -/
theorem youngProjectorRaw_eq_cert (s : YoungShape4) :
    youngProjectorRaw s =
      (1 / (certDen s : ℝ)) • ((cert s).map fun A => (A.c : ℝ) • A.torus).sum := by
  have hD : (certDen s : ℂ) ≠ 0 := by cases s <;> norm_num [certDen]
  ext i j
  have hsum : ∀ l : List ProdAtom,
      (l.map fun A => (A.c : ℝ) • A.torus).sum i j = (certEntry l i j : ℂ) := by
    intro l
    induction l with
    | nil => simp [certEntry]
    | cons A l ih =>
        rw [List.map_cons, List.sum_cons, Matrix.add_apply, ih]
        simp only [certEntry, ProdAtom.torus, Matrix.smul_apply, Matrix.of_apply,
          List.map_cons, List.sum_cons]
        split_ifs
        · rw [Complex.real_smul]; push_cast; ring
        · simp
  have hz : (certDen s : ℂ) * (youngEntryZ s i j : ℂ) = 24 * (certEntry (cert s) i j : ℂ) := by
    exact_mod_cast cert_identity s i j
  rw [Matrix.smul_apply, hsum, Complex.real_smul]
  simp only [youngProjectorRaw, Matrix.map_apply, youngProjectorRawRat_apply]
  push_cast
  field_simp
  linear_combination hz

lemma trace_youngProjectorRaw (s : YoungShape4) :
    Matrix.trace (youngProjectorRaw s) = (youngProjectorTraceRat s : ℂ) := by
  rw [← trace_youngProjectorRawRat s]
  simp [youngProjectorRaw, Matrix.trace, Matrix.map_apply]

/-- Every normalized Young projector `Ω_λ` is a biseparable state. -/
theorem youngProjector_bisep (s : YoungShape4) : Biseparable4₃ (youngProjector s) := by
  apply biseparable_of_cone
  · rw [youngProjector, youngProjectorRaw_eq_cert]
    refine bisepCone_smul _ (by cases s <;> norm_num [youngProjectorTraceRat])
      (bisepCone_smul _ (by positivity) (bisepCone_list_sum _ ?_))
    intro r hr
    obtain ⟨A, _, rfl⟩ := List.mem_map.1 hr
    exact bisepCone_smul _ (Nat.cast_nonneg _) A.torus_cone
  · rw [youngProjector, Matrix.trace_smul, trace_youngProjectorRaw]
    cases s <;> norm_num [youngProjectorTraceRat]

end

end Ppt
