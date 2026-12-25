import Mathlib
import Ppt.Basic
import Ppt.LinearIneq
import Ppt.LinearIneq

namespace Ppt

def wV1 : Weight := ⟨1 / 20, 9 / 20, 1 / 5, 3 / 10⟩

def wV2 : Weight := ⟨7 / 115, 48 / 115, 24 / 115, 36 / 115⟩

def wV3 : Weight := ⟨1 / 14, 9 / 14, 2 / 7, 0⟩

def wV4 : Weight := ⟨3 / 23, 12 / 23, 8 / 23, 0⟩

def wV5 : Weight := ⟨1 / 4, 3 / 4, 0, 0⟩

def wV6 : Weight := ⟨1, 0, 0, 0⟩

lemma wV1_sum : Weight.sum wV1 = 1 := by norm_num [Weight.sum, wV1]
lemma wV2_sum : Weight.sum wV2 = 1 := by norm_num [Weight.sum, wV2]
lemma wV3_sum : Weight.sum wV3 = 1 := by norm_num [Weight.sum, wV3]
lemma wV4_sum : Weight.sum wV4 = 1 := by norm_num [Weight.sum, wV4]
lemma wV5_sum : Weight.sum wV5 = 1 := by norm_num [Weight.sum, wV5]
lemma wV6_sum : Weight.sum wV6 = 1 := by norm_num [Weight.sum, wV6]

lemma wV1_nonneg : Weight.nonneg wV1 := by simp only [Weight.nonneg, wV1]; norm_num
lemma wV2_nonneg : Weight.nonneg wV2 := by simp only [Weight.nonneg, wV2]; norm_num
lemma wV3_nonneg : Weight.nonneg wV3 := by simp only [Weight.nonneg, wV3]; norm_num
lemma wV4_nonneg : Weight.nonneg wV4 := by simp only [Weight.nonneg, wV4]; norm_num
lemma wV5_nonneg : Weight.nonneg wV5 := by simp only [Weight.nonneg, wV5]; norm_num
lemma wV6_nonneg : Weight.nonneg wV6 := by simp only [Weight.nonneg, wV6]; norm_num

macro "prove_ppt_ineq" : tactic =>
  `(tactic| (simp only [pptIneqs, f1, f2, f3, f4, f5, f6, f7, g1, g2, g3, g4, g5, g6]; norm_num))

lemma wV1_ppt_ineq : pptIneqs wV1 := by simp only [wV1]; prove_ppt_ineq
lemma wV2_ppt_ineq : pptIneqs wV2 := by simp only [wV2]; prove_ppt_ineq
lemma wV3_ppt_ineq : pptIneqs wV3 := by simp only [wV3]; prove_ppt_ineq
lemma wV4_ppt_ineq : pptIneqs wV4 := by simp only [wV4]; prove_ppt_ineq
lemma wV5_ppt_ineq : pptIneqs wV5 := by simp only [wV5]; prove_ppt_ineq
lemma wV6_ppt_ineq : pptIneqs wV6 := by simp only [wV6]; prove_ppt_ineq

lemma wV1_in_pppt : pppt wV1 := ⟨wV1_sum, wV1_nonneg, wV1_ppt_ineq⟩
lemma wV2_in_pppt : pppt wV2 := ⟨wV2_sum, wV2_nonneg, wV2_ppt_ineq⟩
lemma wV3_in_pppt : pppt wV3 := ⟨wV3_sum, wV3_nonneg, wV3_ppt_ineq⟩
lemma wV4_in_pppt : pppt wV4 := ⟨wV4_sum, wV4_nonneg, wV4_ppt_ineq⟩
lemma wV5_in_pppt : pppt wV5 := ⟨wV5_sum, wV5_nonneg, wV5_ppt_ineq⟩
lemma wV6_in_pppt : pppt wV6 := ⟨wV6_sum, wV6_nonneg, wV6_ppt_ineq⟩

end Ppt
