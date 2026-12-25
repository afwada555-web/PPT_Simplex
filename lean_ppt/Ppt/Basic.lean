import Mathlib

namespace Ppt

structure Weight where
  w4 : Rat
  w31 : Rat
  w22 : Rat
  w211 : Rat
  deriving DecidableEq

namespace Weight

def sum (w : Weight) : Rat := w.w4 + w.w31 + w.w22 + w.w211

def nonneg (w : Weight) : Prop :=
  0 <= w.w4 ∧ 0 <= w.w31 ∧ 0 <= w.w22 ∧ 0 <= w.w211

/-- Convenience constructor using the simplex relation. -/
def withW211 (w4 w31 w22 : Rat) : Weight :=
  { w4 := w4, w31 := w31, w22 := w22, w211 := 1 - w4 - w31 - w22 }

end Weight

@[ext] lemma Weight.ext (w1 w2 : Weight)
    (h4 : w1.w4 = w2.w4) (h31 : w1.w31 = w2.w31)
    (h22 : w1.w22 = w2.w22) (h211 : w1.w211 = w2.w211) : w1 = w2 := by
  cases w1; cases w2; simp_all

instance : Zero Weight :=
  ⟨{ w4 := 0, w31 := 0, w22 := 0, w211 := 0 }⟩

instance : Add Weight :=
  ⟨fun w1 w2 =>
    { w4 := w1.w4 + w2.w4
      w31 := w1.w31 + w2.w31
      w22 := w1.w22 + w2.w22
      w211 := w1.w211 + w2.w211 }⟩

instance : SMul Rat Weight :=
  ⟨fun a w =>
    { w4 := a * w.w4
      w31 := a * w.w31
      w22 := a * w.w22
      w211 := a * w.w211 }⟩

@[simp] lemma zero_w4 : ((0 : Weight).w4) = 0 := rfl
@[simp] lemma zero_w31 : ((0 : Weight).w31) = 0 := rfl
@[simp] lemma zero_w22 : ((0 : Weight).w22) = 0 := rfl
@[simp] lemma zero_w211 : ((0 : Weight).w211) = 0 := rfl

@[simp] lemma add_w4 (w1 w2 : Weight) : (w1 + w2).w4 = w1.w4 + w2.w4 := rfl
@[simp] lemma add_w31 (w1 w2 : Weight) : (w1 + w2).w31 = w1.w31 + w2.w31 := rfl
@[simp] lemma add_w22 (w1 w2 : Weight) : (w1 + w2).w22 = w1.w22 + w2.w22 := rfl
@[simp] lemma add_w211 (w1 w2 : Weight) : (w1 + w2).w211 = w1.w211 + w2.w211 := rfl

@[simp] lemma smul_w4 (a : Rat) (w : Weight) : (a • w).w4 = a * w.w4 := rfl
@[simp] lemma smul_w31 (a : Rat) (w : Weight) : (a • w).w31 = a * w.w31 := rfl
@[simp] lemma smul_w22 (a : Rat) (w : Weight) : (a • w).w22 = a * w.w22 := rfl
@[simp] lemma smul_w211 (a : Rat) (w : Weight) : (a • w).w211 = a * w.w211 := rfl

instance : Neg Weight :=
  ⟨fun w =>
    { w4 := -w.w4
      w31 := -w.w31
      w22 := -w.w22
      w211 := -w.w211 }⟩

@[simp] lemma neg_w4 (w : Weight) : (-w).w4 = -w.w4 := rfl
@[simp] lemma neg_w31 (w : Weight) : (-w).w31 = -w.w31 := rfl
@[simp] lemma neg_w22 (w : Weight) : (-w).w22 = -w.w22 := rfl
@[simp] lemma neg_w211 (w : Weight) : (-w).w211 = -w.w211 := rfl

instance : Sub Weight :=
  ⟨fun w1 w2 => w1 + -w2⟩

@[simp] lemma sub_w4 (w1 w2 : Weight) : (w1 - w2).w4 = w1.w4 - w2.w4 := by
  show (w1 + -w2).w4 = _; simp [sub_eq_add_neg]
@[simp] lemma sub_w31 (w1 w2 : Weight) : (w1 - w2).w31 = w1.w31 - w2.w31 := by
  show (w1 + -w2).w31 = _; simp [sub_eq_add_neg]
@[simp] lemma sub_w22 (w1 w2 : Weight) : (w1 - w2).w22 = w1.w22 - w2.w22 := by
  show (w1 + -w2).w22 = _; simp [sub_eq_add_neg]
@[simp] lemma sub_w211 (w1 w2 : Weight) : (w1 - w2).w211 = w1.w211 - w2.w211 := by
  show (w1 + -w2).w211 = _; simp [sub_eq_add_neg]

instance : AddCommGroup Weight where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  add_assoc := fun _ _ _ => by ext <;> simp [add_assoc]
  zero_add := fun _ => by ext <;> simp
  add_zero := fun _ => by ext <;> simp
  add_left_neg := fun _ => by ext <;> simp
  add_comm := fun _ _ => by ext <;> simp [add_comm]
  nsmul := fun n w => ⟨(n : Rat) * w.w4, (n : Rat) * w.w31, (n : Rat) * w.w22, (n : Rat) * w.w211⟩
  nsmul_zero := fun _ => by ext <;> simp
  nsmul_succ := fun _ _ => by ext <;> simp [Nat.cast_add, add_mul, add_comm, add_left_comm]
  zsmul := fun n w => ⟨(n : Rat) * w.w4, (n : Rat) * w.w31, (n : Rat) * w.w22, (n : Rat) * w.w211⟩
  zsmul_zero' := fun _ => by ext <;> simp
  zsmul_succ' := fun _ _ => by ext <;> simp [Int.ofNat_eq_coe, Nat.cast_add, add_mul, add_comm, add_left_comm]
  zsmul_neg' := fun _ _ => by ext <;> simp [Int.negSucc_eq, Int.cast_neg, Int.cast_add, add_mul, add_comm, add_left_comm]
  sub_eq_add_neg := fun _ _ => rfl

instance : Module Rat Weight where
  smul := (· • ·)
  one_smul := fun _ => by ext <;> simp
  mul_smul := fun _ _ _ => by ext <;> simp [mul_assoc]
  smul_add := fun _ _ _ => by ext <;> simp [mul_add]
  smul_zero := fun _ => by ext <;> simp
  add_smul := fun _ _ _ => by ext <;> simp [add_mul]
  zero_smul := fun _ => by ext <;> simp

end Ppt
