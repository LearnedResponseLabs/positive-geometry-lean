/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Defs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d : ℕ}

lemma dot_self_nonneg (u : Fin N → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma dot_self_pos (u : Fin N → ℝ) (hu : u ≠ 0) : 0 < u ⬝ᵥ u :=
  lt_of_le_of_ne (dot_self_nonneg u) (fun h => hu (dotProduct_self_eq_zero.mp h.symm))

lemma normalized_unit (u : Fin N → ℝ) (hu : u ≠ 0) :
    ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) ⬝ᵥ ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) = 1 := by
  have hp := dot_self_pos u hu
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hp.le]
  exact inv_mul_cancel₀ hp.ne'

/-- Orthonormal pair extension for one prescribed unit vector. -/
lemma extend_unit (u : Fin (d+1) → ℝ) (hu : u ⬝ᵥ u = 1) :
    ∃ U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ,
      Orthonormal U ∧ (fun i => U i 0) = u := by
  classical
  let v : Fin (d+1) → EuclideanSpace ℝ (Fin (d+1)) := fun _ => WithLp.toLp 2 u
  let s : Set (Fin (d+1)) := {0}
  have ho : _root_.Orthonormal ℝ (s.restrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    have hi' : i=0 := hi
    have hj' : j=0 := hj
    subst i; subst j
    simp only [Set.restrict_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa only [v,WithLp.ofLp_toLp,star_trivial,hu,ite_true]
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i j => b j i
  refine ⟨U,?_,?_⟩
  · change U.transpose*U=1
    ext i j
    change (∑ a, U a i * U a j) = if i=j then 1 else 0
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    simpa [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  · have h := hb 0 (by simp [s])
    simpa [U,v] using congrArg (fun z : EuclideanSpace ℝ (Fin (d+1)) => (z : Fin (d+1) → ℝ)) h

lemma adapt_vector (a : Fin (d+1) → ℝ) :
    ∃ U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ,
      Orthonormal U ∧ ∀ i : Fin d, (U.transpose.mulVec a) i.succ = 0 := by
  by_cases ha : a=0
  · refine ⟨1,by simp [Layer3.Orthonormal],?_⟩
    simp [ha]
  · let s := Real.sqrt (a ⬝ᵥ a)
    have hs : s ≠ 0 := (Real.sqrt_pos.mpr (dot_self_pos a ha)).ne'
    obtain ⟨U,hU,h0⟩ := extend_unit (s⁻¹ • a) (normalized_unit a ha)
    have he : a = s • (fun j => U j 0) := by
      rw [h0, smul_smul, mul_inv_cancel₀ hs, one_smul]
    refine ⟨U,hU,?_⟩
    intro i
    have hh := congrFun (congrFun hU i.succ) 0
    change (∑ j, U j i.succ * U j 0) = _ at hh
    rw [he, Matrix.mulVec_smul]
    change s * (∑ j, U j i.succ * U j 0) = 0
    rw [hh]
    simp

lemma adapt_rows (Z : Matrix (Fin (d+1)) (Fin N) ℝ) (hZ : FullRowRank Z)
    (u : Fin N → ℝ) :
    ∃ (Q : Matrix (Fin N) (Fin (d+1)) ℝ) (R : Matrix (Fin (d+1)) (Fin (d+1)) ℝ),
      Orthonormal Q ∧ R.det ≠ 0 ∧ Z = R * Q.transpose ∧
      ∀ i : Fin d, Q.transpose i.succ ⬝ᵥ u = 0 := by
  obtain ⟨Q,R,hQ,hR,rfl⟩ := normalize_rows Z hZ
  obtain ⟨U,hU,ht⟩ := adapt_vector (Q.transpose.mulVec u)
  have hu : U * U.transpose = 1 := mul_eq_one_comm.mp hU
  have hd : U.det ≠ 0 := by
    have h := congrArg Matrix.det hU
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    intro hz
    simp [hz] at h
  refine ⟨Q*U,R*U,?_,by simpa only [Matrix.det_mul] using mul_ne_zero hR hd,?_,?_⟩
  · change (Q*U).transpose*(Q*U)=1
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q.transpose Q, hQ, Matrix.one_mul, hU]
  · simp only [Matrix.transpose_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc R U U.transpose, hu, Matrix.mul_one]
  · intro i
    change ((Q*U).transpose.mulVec u) i.succ=0
    simpa only [Matrix.transpose_mul, Matrix.mulVec_mulVec] using ht i

lemma unit_dot_bound (u v : Fin N → ℝ) (hu : u ⬝ᵥ u=1) (hv : v ⬝ᵥ v=1) :
    (v ⬝ᵥ u)^2 ≤ 1 := by
  have h := dot_self_nonneg (u - (v ⬝ᵥ u) • v)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hu, hv, dotProduct_comm u v] at h
  nlinarith

lemma unit_dot_rigid (u v : Fin N → ℝ) (hu : u ⬝ᵥ u=1) (hv : v ⬝ᵥ v=1)
    (h : (v ⬝ᵥ u)^2=1) : u = (v ⬝ᵥ u) • v := by
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hu, hv, dotProduct_comm u v]
  nlinarith

end CyclicPoint.Layer8b
