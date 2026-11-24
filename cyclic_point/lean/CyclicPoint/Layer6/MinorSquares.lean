/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.MinorConversion
noncomputable section
open scoped BigOperators ComplexConjugate
open Matrix
namespace CyclicPoint.Layer6

lemma normSq_real_det {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    Complex.normSq (A.map Complex.ofReal).det = A.det^2 := by
  change Complex.normSq (Complex.ofRealHom.mapMatrix A).det = _
  rw [← Complex.ofRealHom.map_det]
  simp [Complex.normSq_apply, pow_two]
lemma normSq_conversion (m : ℕ) : Complex.normSq ((-2*Complex.I)^m) = 4^m := by
  rw [map_pow]
  congr 1
  norm_num [Complex.normSq_apply]

lemma minor_normSq {n k : ℕ} (I : Bases n k) :
    (4 : ℝ)^(k/2) * plucker (karp k n) I^2 = Complex.normSq (centeredWaves (minorAngles I)).det := by
  have even_case (m : ℕ) (I : Bases n (2*m)) :
      (4 : ℝ)^m * plucker (karp (2*m) n) I^2 = Complex.normSq (centeredWaves (minorAngles I)).det := by
    have h := congrArg (fun A : Matrix (Fin (2*m)) (Fin (2*m)) ℂ => Complex.normSq A.det)
      (even_minor_conversion I)
    rwa [Matrix.det_mul, map_mul, pairConvert_det, normSq_conversion,
      normSq_real_det, normSq_det_permute] at h
  have odd_case (m : ℕ) (I : Bases n (2*m+1)) :
      (4 : ℝ)^m * plucker (karp (2*m+1) n) I^2 = Complex.normSq (centeredWaves (minorAngles I)).det := by
    have h := congrArg (fun A : Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℂ => Complex.normSq A.det)
      (odd_minor_conversion I)
    rwa [Matrix.det_mul, map_mul, oddConvert_det, normSq_conversion,
      normSq_real_det, normSq_det_permute] at h
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have hk : k=2*(k/2) := by omega
    obtain ⟨m,rfl⟩ : ∃m,k=2*m := ⟨k/2,hk⟩
    simpa using even_case m I
  · have hk : k=2*(k/2)+1 := by omega
    obtain ⟨m,rfl⟩ : ∃m,k=2*m+1 := ⟨k/2,hk⟩
    simpa [show (2*m+1)/2=m by omega] using odd_case m I

lemma sum_card_Ioi (k : ℕ) : (∑ a : Fin k, (Finset.Ioi a).card) = k*(k-1)/2 := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range]
  exact (Finset.sum_range_reflect (fun i => i) k).trans (Finset.sum_range_id k)

lemma product_sine_square {k : ℕ} (θ : Fin k → ℝ) :
    Complex.normSq (centeredWaves θ).det =
      (4 : ℝ)^(k*(k-1)/2) *
        (∏ a : Fin k, ∏ b : Fin k, if a<b then Real.sin ((θ b-θ a)/2) else 1)^2 := by
  rw [centered_normSq]
  simp_rw [wave_difference, Finset.prod_mul_distrib, Finset.prod_const,
    ← Finset.prod_pow, Finset.prod_pow_eq_pow_sum, sum_card_Ioi]
  congr 2
  funext a
  simp only [ite_pow, one_pow]
  rw [← Finset.prod_filter]
  congr 1
  ext b
  simp

lemma minor_square_product {n k : ℕ} (I : Bases n k) :
    (4 : ℝ)^(k/2) * plucker (karp k n) I^2 =
      (4 : ℝ)^(k*(k-1)/2) *
        (∏ a : Fin k, ∏ b : Fin k, if a<b then
          Real.sin (Real.pi*((TP.index I b).val-(TP.index I a).val)/n) else 1)^2 := by
  rw [minor_normSq, product_sine_square]
  congr 2
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro b _
  split_ifs
  · congr 1
    dsimp [minorAngles]
    ring
  · rfl
end CyclicPoint.Layer6
