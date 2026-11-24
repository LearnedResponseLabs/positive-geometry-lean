/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Defs
import CyclicPoint.Layer2Applications
import TP.CauchyBinet
import Mathlib.Tactic.Linarith
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer3

theorem cauchyBinet_bases {n r : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) :
    (A * B).det = ∑ I : Bases n r,
      (A.submatrix id (TP.index I)).det * (B.submatrix (TP.index I) id).det := by
  classical
  rw [TP.cauchyBinet, Finset.sum_subtype (p := fun S : Finset (Fin n) => S.card = r) _ (by intro S; simp)]
  apply Finset.sum_congr rfl
  intro I _
  simp only [dif_pos I.property]
  rfl

theorem plucker_mul {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) :
    pluckerOf (M * Q) = (Layer1.compound M).mulVec (pluckerOf Q) := by
  funext I
  have h : (M * Q).submatrix (TP.index I) id = M.submatrix (TP.index I) id * Q := by
    ext a b
    simp [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [pluckerOf, h, cauchyBinet_bases]
  rfl

theorem gramPlucker {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) :
    (Q.transpose * Q).det = ∑ I : Bases n r, (pluckerOf Q I)^2 := by
  rw [cauchyBinet_bases]
  apply Finset.sum_congr rfl
  intro I _
  have h : Q.transpose.submatrix id (TP.index I) =
      (Q.submatrix (TP.index I) id).transpose := rfl
  rw [h, Matrix.det_transpose, pow_two]
  rfl

theorem plucker_ne_zero {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (hQ : Orthonormal Q) : pluckerOf Q ≠ 0 := by
  intro hz
  have h := gramPlucker Q
  rw [hQ, Matrix.det_one] at h
  simp only [hz, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at h
  norm_num at h

theorem columnChange {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) :
    pluckerOf (Q * B) = B.det • pluckerOf Q := by
  funext I
  have h : (Q * B).submatrix (TP.index I) id = Q.submatrix (TP.index I) id * B := by
    ext a b
    simp [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [pluckerOf, h, Matrix.det_mul]
  simp [pluckerOf, mul_comm]

theorem invariantPlucker {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
    (h : M * Q = Q * B) :
    (Layer1.compound M).mulVec (pluckerOf Q) = B.det • pluckerOf Q := by
  rw [← plucker_mul, h, columnChange]

lemma rayleighValue_unique {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ)
    (a b : ℝ) (ha : PG.LinearAlgebra.RayleighMaximum H a)
    (hb : PG.LinearAlgebra.RayleighMaximum H b) : a = b := by
  obtain ⟨u, hu, hAu⟩ := ha.1
  obtain ⟨v, hv, hAv⟩ := hb.1
  have hab := hb.2 u
  have hba := ha.2 v
  rw [hu, mul_one, hAu] at hab
  rw [hv, mul_one, hAv] at hba
  exact le_antisymm hab hba

theorem evenPositivity_of_topCompound {n r : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (hr : Even r) (hr0 : 0 < r) (hrn : r < n)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : Orthonormal Q)
    (B : Matrix (Fin r) (Fin r) ℝ) (hInv : weightedSign s * Q = Q * B)
    (hTop : PG.LinearAlgebra.RayleighMaximum (Layer1.compound (r:=r) (weightedSign s)) B.det) :
    OneStrictSign Q := by
  letI := Layer2.bases_nonempty hrn.le
  obtain ⟨L, v, hL, hv, _, _, hline⟩ := Layer2.evenCompoundPerron hr hr0 hrn s hs
  have heq := rayleighValue_unique _ B.det L hTop hL
  subst L
  have he : PG.LinearAlgebra.Eigen (Layer1.compound (weightedSign s)) B.det (pluckerOf Q) := by
    intro I
    exact congrFun (invariantPlucker (weightedSign s) Q B hInv) I
  have hs := PG.LinearAlgebra.sign_of_multiple v (pluckerOf Q) hv
    (plucker_ne_zero Q hQ) ((hline _).mp he)
  rcases hs with hp | hn
  · exact Or.inl hp
  · exact Or.inr (fun I => neg_pos.mp (hn I))

theorem oddPositivity_of_topContracted {n k : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (hk : Even k) (hkn : k+1 < n)
    (Q : Matrix (Fin n) (Fin k) ℝ) (hQ : Orthonormal (lineFrame s Q))
    (L : ℝ) (hTop : PG.LinearAlgebra.RayleighMaximum
      (Layer1.contracted (k:=k) (weightedSign s) s) L)
    (hEigen : PG.LinearAlgebra.Eigen (Layer1.contracted (weightedSign s) s) L
      (pluckerOf (lineFrame s Q))) : OneStrictSign (lineFrame s Q) := by
  letI := Layer2.bases_nonempty hkn.le
  obtain ⟨L', v, hL, hv, _, _, hline⟩ := Layer2.oddContractedPerron hk hkn s hs
  have heq := rayleighValue_unique _ L L' hTop hL
  subst L'
  have hsign := PG.LinearAlgebra.sign_of_multiple v (pluckerOf (lineFrame s Q)) hv
    (plucker_ne_zero _ hQ) ((hline _).mp hEigen)
  rcases hsign with hp | hn
  · exact Or.inl hp
  · exact Or.inr (fun I => neg_pos.mp (hn I))

end CyclicPoint.Layer3
