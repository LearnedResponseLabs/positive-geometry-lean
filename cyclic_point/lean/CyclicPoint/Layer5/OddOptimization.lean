/- SPDX-License-Identifier: Apache-2.0
The normalized contraction argument follows Layer3.OddSign, preserving its scale. -/
import CyclicPoint.Layer5.Optimization
noncomputable section
open scoped BigOperators
open Matrix CyclicPoint.Layer3
namespace CyclicPoint.Layer5
variable {q m : ℕ}

lemma odd_rayleigh (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (hm : 1 ≤ m) (hq : 2*m+1 ≤ q)
    (Q : Matrix (Fin q) (Fin (2*m)) ℝ) (hQ : IsTopEigenspace (gram (compressed s)) Q) :
    PG.LinearAlgebra.RayleighMaximum (Layer1.contracted (k:=2*m) (weightedSign s) s)
      (Layer1.normSq s * (Q.transpose * compressed s * Q).det) ∧
    PG.LinearAlgebra.Eigen (Layer1.contracted (k:=2*m) (weightedSign s) s)
      (Layer1.normSq s * (Q.transpose * compressed s * Q).det) (pluckerOf (lineFrame s Q)) := by
  have hp := oddColumnsPerp s Q hQ (by omega)
  have hs0 : s ≠ 0 := by
    intro hz
    have hh := hs ⟨0,by omega⟩
    simp [hz] at hh
  have hF := lineFrame_orthonormal s hs0 Q hQ.2.1 hp
  have hnpos : 0 < Layer1.normSq s := by
    change 0 < dotProduct s s
    rw [← pg_norm_eq_dot]
    exact PG.LinearAlgebra.normSq_pos s hs0
  have hroot : Real.sqrt (Layer1.normSq s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnpos)
  let u : Fin q → ℝ := fun i => s i / Real.sqrt (Layer1.normSq s)
  have hu : dotProduct u u = 1 := congrFun (congrFun hF 0) 0
  have hKu : (compressed s).mulVec u = 0 := by
    have he : u = (Real.sqrt (Layer1.normSq s))⁻¹ • s := by
      ext i; simp [u, div_eq_mul_inv, mul_comm]
    rw [he, Matrix.mulVec_smul, compressed_kills, smul_zero]
  have hpu : columnsPerp u Q := by
    intro j
    change (∑ i, (s i / Real.sqrt (Layer1.normSq s)) * Q i j) = 0
    simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
    rw [← Finset.sum_mul, hp j, zero_mul]
  have hback : Real.sqrt (Layer1.normSq s) • u = s := by
    ext i
    change Real.sqrt (Layer1.normSq s) * (s i / Real.sqrt (Layer1.normSq s)) = s i
    field_simp
  obtain ⟨hRay,hEig⟩ := contracted_unit_top (compressed s) (compressed_skew s) u hu hKu Q hQ hpu
    (⟨m,by omega⟩) (by omega)
  have hscale : Layer1.contracted (k:=2*m) (weightedSign s) s =
      Layer1.normSq s • Layer1.contracted (compressed s) u := by
    have hproj : Layer1.contracted (k:=2*m) (compressed s) s = Layer1.contracted (weightedSign s) s := by
      ext I J
      exact Layer1.contractedProjection _ _ I J
    rw [← hproj]
    calc
      _ = Layer1.contracted (compressed s) (Real.sqrt (Layer1.normSq s) • u) :=
        congrArg (Layer1.contracted (compressed s)) hback.symm
      _ = _ := by rw [contracted_smul_vector, Real.sq_sqrt hnpos.le]
  constructor
  · rw [hscale]
    constructor
    · obtain ⟨v,hv,hval⟩ := hRay.1
      refine ⟨v,hv,?_⟩
      rw [pg_quadratic_smul, hval]
    · intro x
      rw [pg_quadratic_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hRay.2 x) hnpos.le
  · have he : (Layer1.contracted (k:=2*m) (weightedSign s) s).mulVec (pluckerOf (lineFrame s Q)) =
        (Layer1.normSq s * (Q.transpose * compressed s * Q).det) • pluckerOf (lineFrame s Q) := by
      rw [hscale, Matrix.smul_mulVec]
      change Layer1.normSq s • ((Layer1.contracted (compressed s) u).mulVec
        (pluckerOf (adjoinColumn u Q))) = _
      rw [hEig, smul_smul]
      rfl
    intro I
    exact congrFun he I

set_option backward.isDefEq.respectTransparency false in
theorem weighted_odd (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (hm : 1 ≤ m) (hq : 2*m+1 ≤ q)
    (Q : Matrix (Fin q) (Fin (2*m)) ℝ) (hQ : IsTopEigenspace (gram (compressed s)) Q)
    (Z : Matrix (Fin (2*m+1)) (Fin q) ℝ) (hZ : FullRowRank Z) :
    weightedPart s Z ≤ Layer1.normSq s * (Q.transpose * compressed s * Q).det ∧
    (weightedPart s Z = Layer1.normSq s * (Q.transpose * compressed s * Q).det ↔
      SamePlane Z (lineFrame s Q).transpose) := by
  let H := Layer1.contracted (k:=2*m) (weightedSign s) s
  let L := Layer1.normSq s * (Q.transpose * compressed s * Q).det
  have hs0 : s ≠ 0 := by
    intro hz
    have hh := hs ⟨0,by omega⟩
    simp [hz] at hh
  have hF := lineFrame_orthonormal s hs0 Q hQ.2.1 (oddColumnsPerp s Q hQ (by omega))
  obtain ⟨hRay,hEig⟩ := odd_rayleigh s hs hm hq Q hQ
  apply weighted_operator s H L (lineFrame s Q) hF hRay hEig ?_ ?_ Z hZ
  · intro W
    rw [Layer4.odd_numerator, bordered_cauchyBinet]
    unfold PG.LinearAlgebra.quadratic
    apply Finset.sum_congr rfl
    intro I _
    apply Finset.sum_congr rfl
    intro J _
    exact congrArg (fun x => x * plucker W J) (mul_comm _ _)
  · intro W hW hv
    rcases lt_or_eq_of_le hq with hlt | heq
    · letI := Layer2.bases_nonempty hq
      obtain ⟨L',v,hR,_,_,_,hl⟩ := Layer2.oddContractedPerron (show Even (2*m) from ⟨m,by omega⟩) hlt s hs
      have heL : L' = L := rayleighValue_unique _ _ _ hR hRay
      subst L'
      have he : PG.LinearAlgebra.Eigen H L (plucker W) := by
        apply (PG.LinearAlgebra.rayleighEquality H ?_ L hRay _).mp hv
        exact Layer2.oddContractedSymmetric _ (Layer2.weightedSkew s) ⟨m,by omega⟩ s
      exact samePlane_of_eigenline H L (lineFrame s Q) hF
        (perron_line H L v _ (plucker_ne_zero _ hF) hEig hl) W hW he
    · subst q
      exact samePlane_full W _ hW (orthonormal_fullRank _ hF)
end CyclicPoint.Layer5
