import Ppt.QI4QutritCacheHeavy1

namespace Ppt

/-! ## Batch 2: Young weights of product states -/

set_option maxHeartbeats 4000000

def w_sym01_phi_diag : Weight := ⟨(7 : Rat) / 18, (1 : Rat) / 2, (1 : Rat) / 9, 0⟩
def w_antisym01_antisym01 : Weight := ⟨0, 0, 1, 0⟩
def w_e00_e01 : Weight := ⟨(1 : Rat) / 4, (3 : Rat) / 4, 0, 0⟩
def w_e01_antisym01 : Weight := ⟨0, (1 : Rat) / 2, (1 : Rat) / 2, 0⟩

lemma weightOfRat_rho_sym01_phi_diag : weightOfRat rho_sym01_phi_diag = w_sym01_phi_diag := by
  rw [weightOfRat_eq]; kernel_decide
lemma weightOfRat_rho_antisym01_antisym01 :
    weightOfRat rho_antisym01_antisym01 = w_antisym01_antisym01 := by
  rw [weightOfRat_eq]; kernel_decide
lemma weightOfRat_rho_e00_e01 : weightOfRat rho_e00_e01 = w_e00_e01 := by
  rw [weightOfRat_eq]; kernel_decide
lemma weightOfRat_rho_e01_antisym01 : weightOfRat rho_e01_antisym01 = w_e01_antisym01 := by
  rw [weightOfRat_eq]; kernel_decide

end Ppt
