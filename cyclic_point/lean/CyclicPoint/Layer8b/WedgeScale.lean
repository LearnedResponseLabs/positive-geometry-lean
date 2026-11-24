/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.WedgeValue
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d : ℕ}

lemma comass_smul (α : Bases N d → ℝ) (c a : ℝ) (ha : 0≤a) (hc : IsComass α c) :
    IsComass (a • α) (a*c) := by
  refine ⟨mul_nonneg ha hc.1,?_,?_⟩
  · intro Z
    rw [formEval_smul,mul_pow,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc.2.1 Z) (sq_nonneg a)
  · obtain ⟨Z,hZ,he⟩ := hc.2.2
    refine ⟨Z,hZ,?_⟩
    rw [formEval_smul,mul_pow,mul_pow,he,mul_assoc]

lemma comassPerp_smul_vector (η : Fin N → ℝ) (α : Bases N d → ℝ)
    (a : ℝ) (ha : a ≠ 0) (c : ℝ) (hc : IsComassPerp η α c) :
    IsComassPerp (a • η) α c := by
  have hz (Z : Matrix (Fin d) (Fin N) ℝ) : Z.mulVec (a • η)=0 ↔ Z.mulVec η=0 := by
    rw [Matrix.mulVec_smul,smul_eq_zero]
    simp [ha]
  exact ⟨hc.1,fun Z hZ => hc.2.1 Z ((hz Z).mp hZ),
    by obtain ⟨Z,hp,hf,he⟩ := hc.2.2; exact ⟨Z,(hz Z).mpr hp,hf,he⟩⟩

theorem wedge_eta_comass (η : Fin N → ℝ) (hη : η ≠ 0) (α : Bases N d → ℝ)
    (hα : OnPerp ((Real.sqrt (η ⬝ᵥ η))⁻¹ • η) α) (c : ℝ) (hc : IsComassPerp η α c) :
    IsComass (wedgeOne η α) (Real.sqrt (η ⬝ᵥ η) * c) := by
  have hs : Real.sqrt (η ⬝ᵥ η) ≠ 0 := (Real.sqrt_pos.mpr (dot_self_pos η hη)).ne'
  have h := wedge_line_comass _ (normalized_unit η hη) α hα c
    (comassPerp_smul_vector η α _ (inv_ne_zero hs) c hc)
  have hh := comass_smul _ c (Real.sqrt (η ⬝ᵥ η)) (Real.sqrt_nonneg _) h
  rw [← wedgeOne_smul,smul_smul,mul_inv_cancel₀ hs,one_smul] at hh
  exact hh

end CyclicPoint.Layer8b
