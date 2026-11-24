/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Restriction
import CyclicPoint.Layer8b.Projection
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d k : ℕ}

lemma comassPerp_of_frame (u : Fin N → ℝ) (S : Matrix (Fin N) (Fin d) ℝ)
    (hS : S.transpose*S=1) (hP : S*S.transpose=perpProj u) (hperp : S.transpose.mulVec u=0)
    (α : Bases N k → ℝ) (c : ℝ) (hc : IsComass (pullback α S) c) :
    IsComassPerp u α c := by
  refine ⟨hc.1,?_,?_⟩
  · intro Z hz
    have he : (Z*S)*S.transpose=Z := by
      rw [Matrix.mul_assoc,hP,mul_perpProj u Z hz]
    have hg := image_gram S hS (Z*S)
    rw [he] at hg
    have h := hc.2.1 (Z*S)
    rw [pullback_eval,he,← hg] at h
    exact h
  · obtain ⟨Y,hY,he⟩ := hc.2.2
    refine ⟨Y*S.transpose,?_,(image_fullRank S hS Y).mp hY,?_⟩
    · rw [← Matrix.mulVec_mulVec,hperp,Matrix.mulVec_zero]
    · rw [pullback_eval] at he
      simpa only [image_gram S hS Y] using he

lemma perpProj_normalized (η : Fin N → ℝ) :
    perpProj ((Real.sqrt (η ⬝ᵥ η))⁻¹ • η) = Layer1.projection η := by
  ext i j
  simp only [perpProj,Matrix.sub_apply,Matrix.one_apply,Matrix.vecMulVec_apply,
    Pi.smul_apply,smul_eq_mul,Layer1.projection]
  congr 1
  calc
    _ = η i*η j/(Real.sqrt (η ⬝ᵥ η))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (dot_self_nonneg η)]; rfl

end CyclicPoint.Layer8b
