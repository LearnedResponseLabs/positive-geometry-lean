/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer4.EvenNumerator
noncomputable section
open scoped BigOperators
open PG.LinearAlgebra
namespace CyclicPoint.Layer4

lemma border_isAlt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsAlt A)
    (s : Fin n → ℝ) : IsAlt (border A s) := by
  constructor
  · ext i j
    change border A s j i = -border A s i j
    cases i <;> cases j <;> simp only [border, neg_zero, neg_neg]
    exact alt_entry hA _ _
  · intro i; cases i <;> simp [border, hA.2]

/-- Extend a row by zero at the star coordinate. -/
def starLift {n : ℕ} : (Fin n → ℝ) →ₗ[ℝ] (Option (Fin n) → ℝ) where
  toFun v := Option.elim' 0 v
  map_add' v w := by funext i; cases i <;> simp
  map_smul' c v := by funext i; cases i <;> simp

/-- Identity on the star, with X on the ordinary coordinates. -/
def starRows {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) :
    Matrix (Option (Fin k)) (Option (Fin n)) ℝ
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some i, some j => X i j

lemma starRows_congr {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    starRows X * border A s * (starRows X).transpose =
      border (X*A*X.transpose) (X.mulVec s) := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option, starRows,
      border, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_comm]

lemma pf_exists_form_options {n m : ℕ} (A : Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    (hA : IsAlt A) :
    ∃ F : (Option (Fin n) → ℝ) [⋀^Fin (2*m)]→ₗ[ℝ] ℝ,
      ∀ X : Matrix (Fin (2*m)) (Option (Fin n)) ℝ, F X = pf (X*A*X.transpose) := by
  obtain ⟨F, hF⟩ := pairingRec_exists_form A.toBilin'
    (fun x => by rw [Matrix.toBilin'_apply]; exact alt_quadratic hA x) m
  refine ⟨F, fun X => ?_⟩
  erw [hF, ← pf_pairing_matrix]
  congr 1
  ext i j
  simp only [Matrix.toBilin'_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma odd_exists_form {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsAlt A)
    (s : Fin n → ℝ) :
    ∃ G : (Fin n → ℝ) [⋀^Fin (2*m+1)]→ₗ[ℝ] ℝ,
      ∀ X : Matrix (Fin (2*m+1)) (Fin n) ℝ, G X =
        pf ((border (X*A*X.transpose) (X.mulVec s)).submatrix (starIndex m) (starIndex m)) := by
  obtain ⟨F, hF⟩ := pf_exists_form_options (m := m+1) (border A s) (border_isAlt A hA s)
  let e : Fin (2*(m+1)) ≃ Fin ((2*m+1)+1) := finCongr (by omega)
  let G := (((F.domDomCongr e).curryLeft (Pi.single none 1)).compLinearMap starLift)
  refine ⟨G, fun X => ?_⟩
  have hv : (fun i => Matrix.vecCons (Pi.single none 1) (fun j => starLift (X j)) (e i)) =
      (starRows X).submatrix (starIndex m) id := by
    funext i j
    let k := e i
    have hi : i = e.symm k := (e.symm_apply_apply i).symm
    rw [hi]
    cases k using Fin.cases with
    | zero =>
      have hz : e.symm 0 = 0 := rfl
      have he0 : e 0 = 0 := rfl
      simp [hz, he0, starIndex_zero, Matrix.submatrix_apply, starRows, Pi.single_apply]
      cases j <;> rfl
    | succ k =>
      have hk : e.symm k.succ = pfPartner k := rfl
      simp [hk, starIndex_partner, Matrix.submatrix_apply, starRows, starLift]
      cases j <;> rfl
  change F (fun i => Matrix.vecCons (Pi.single none 1) (fun j => starLift (X j)) (e i)) = _
  rw [hv, hF]
  have hm : ((starRows X).submatrix (starIndex m) id) * border A s *
      ((starRows X).submatrix (starIndex m) id).transpose =
      (starRows X * border A s * (starRows X).transpose).submatrix (starIndex m) (starIndex m) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [hm, starRows_congr]

lemma odd_pf_numerator {n m : ℕ} (s : Fin n → ℝ) (X : Matrix (Fin (2*m+1)) (Fin n) ℝ) :
    pf ((border (X*weightedSign s*X.transpose) (X.mulVec s)).submatrix (starIndex m) (starIndex m)) =
      ∑ I : Bases n (2*m+1), coefficient s I * plucker X I := by
  obtain ⟨G, hG⟩ := odd_exists_form (m := m) (weightedSign s) (weightedSign_isAlt s) s
  rw [← hG, alternating_eq_sum_minors]
  apply Finset.sum_congr rfl
  intro I _
  erw [hG]
  let Y : Matrix (Fin (2*m+1)) (Fin n) ℝ := fun i => Pi.single (TP.index I i) 1
  have hY : Y * weightedSign s * Y.transpose =
      (weightedSign s).submatrix (TP.index I) (TP.index I) := by
    rw [← toBilin_congr]
    ext i j
    exact Matrix.toBilin'_single (weightedSign s) (TP.index I i) (TP.index I j)
  have hYs : Y.mulVec s = s ∘ TP.index I := by
    funext i
    simp [Y, Matrix.mulVec, dotProduct, Pi.single_apply]
  change (X.submatrix id (TP.index I)).det *
    pf ((border (Y*weightedSign s*Y.transpose) (Y.mulVec s)).submatrix (starIndex m) (starIndex m)) = _
  rw [hY, hYs, starSign_pf]
  exact mul_comm _ _

theorem odd_numerator {n m : ℕ} (s : Fin n → ℝ) (X : Matrix (Fin (2*m+1)) (Fin n) ℝ) :
    (∑ I : Bases n (2*m+1), coefficient s I * plucker X I)^2 =
      (border (X * weightedSign s * X.transpose) (X.mulVec s)).det := by
  rw [← odd_pf_numerator, pf_sq]
  · exact Matrix.det_submatrix_equiv_self _ _
  · exact isAlt_submatrix _
      (border_isAlt _ (isAlt_congr _ (weightedSign_isAlt s) X) _) _ (starIndex m).injective

theorem odd_numerator_unweighted {n m : ℕ} (X : Matrix (Fin (2*m+1)) (Fin n) ℝ) :
    (PG.total (bases n (2*m+1)) (TP.maxMinor X))^2 =
      (border (X * signMatrix n * X.transpose) (X.mulVec (fun _ => 1))).det := by
  simpa [total_eq_sum_plucker, coefficient, weightedSign] using
    odd_numerator (fun _ => 1) X
end CyclicPoint.Layer4
