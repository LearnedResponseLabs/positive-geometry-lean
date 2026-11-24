/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Projection
noncomputable section
open scoped BigOperators Matrix
namespace CyclicPoint.Layer8

lemma sum_prefix {n m : ℕ} (hm : m ≤ n) (f : Fin n → ℝ) :
    (∑ i : Fin n, if i.val < m then f i else 0) = ∑ a : Fin m, f (Fin.castLE hm a) := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
  · intro i hi; exact Finset.mem_univ _
  · intro i hi j hj hij; exact Fin.ext (congrArg (fun a : Fin m => a.val) hij)
  · intro a _
    exact ⟨Fin.castLE hm a, by simp [a.isLt], rfl⟩
  · intro i hi; rfl

lemma row_mass_sum {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℂ) (hB : Bᴴ * B = 1) :
    (∑ i, ∑ a, Complex.normSq (B i a)) = m := by
  rw [Finset.sum_comm]
  have hc (a : Fin m) : ∑ i, Complex.normSq (B i a) = 1 := by
    have h := cNorm_frame B hB (Pi.single a 1)
    simpa [cNorm, Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] using h
  simp_rw [hc]
  simp

lemma column_energy {n m : ℕ} (d : Fin n → ℝ) (e : Fin m → ℝ)
    (B : Matrix (Fin n) (Fin m) ℂ)
    (hD : Bᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * B =
      Matrix.diagonal (fun a => (e a : ℂ))) (a : Fin m) :
    (∑ i, d i * Complex.normSq (B i a)) = e a := by
  have h := cQuad_compression (Matrix.diagonal (fun i => (d i : ℂ))) B (Pi.single a 1)
  rw [hD, cQuad_diagonal, cQuad_diagonal] at h
  simpa [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] using h

lemma spectral_mass_saturation {n m : ℕ} (hm : m < n) (d w : Fin n → ℝ)
    (hd : Antitone d) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hmass : ∑ i, w i = m)
    (htrace : ∑ i, d i * w i = ∑ a : Fin m, d (Fin.castLE hm.le a)) :
    (∀ i, d ⟨m,hm⟩ < d i → w i = 1) ∧
    (∀ i, d i < d ⟨m,hm⟩ → w i = 0) := by
  classical
  let c := d ⟨m,hm⟩
  let loss : Fin n → ℝ := fun i =>
    if i.val < m then (d i-c)*(1-w i) else (c-d i)*w i
  have hloss : ∀ i, 0 ≤ loss i := by
    intro i
    dsimp [loss]
    split_ifs with hi
    · exact mul_nonneg (sub_nonneg.mpr (hd (by change i.val ≤ m; omega)))
        (sub_nonneg.mpr (hw1 i))
    · exact mul_nonneg (sub_nonneg.mpr (hd (by change m ≤ i.val; omega))) (hw0 i)
  have hexpand (i : Fin n) : loss i =
      (if i.val < m then d i else 0) - d i*w i -
      c*((if i.val < m then 1 else 0)-w i) := by
    dsimp [loss]
    split_ifs <;> ring
  have hsum : ∑ i, loss i = 0 := by
    simp_rw [hexpand]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, sum_prefix hm.le d, sum_prefix hm.le (fun _ => 1),
      hmass, htrace]
    simp
  have hz (i : Fin n) : loss i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hloss j)).mp hsum i (Finset.mem_univ i)
  constructor
  · intro i hi
    have hilt : i.val < m := by
      by_contra hh
      have hh' := hd (show (⟨m,hm⟩ : Fin n) ≤ i by change m ≤ i.val; omega)
      linarith
    have hh := hz i
    rw [show loss i = (d i-c)*(1-w i) by simp [loss,hilt]] at hh
    have he := (mul_eq_zero.mp hh).resolve_left (ne_of_gt (sub_pos.mpr hi))
    linarith
  · intro i hi
    have hile : m ≤ i.val := by
      by_contra hh
      have hh' := hd (show i ≤ (⟨m,hm⟩ : Fin n) by change i.val ≤ m; omega)
      linarith
    have hh := hz i
    rw [show loss i = (c-d i)*w i by simp [loss,show ¬i.val<m by omega]] at hh
    exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt (sub_pos.mpr hi))

end CyclicPoint.Layer8
