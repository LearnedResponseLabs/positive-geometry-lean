/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Values
import CyclicPoint.Controls
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5
namespace CyclicPoint.Layer6

@[simp] lemma weightedPart_ones {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) :
    weightedPart (ones n) X = part X := by
  simp only [weightedPart, coefficient_ones, one_mul, part, PG.participation,
    Layer4.total_eq_sum_plucker, squares_gram]

lemma fullRank_of_rowChange {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) (h : FullRowRank (R*X)) : FullRowRank X := by
  obtain ⟨I,hI⟩ := exists_plucker_ne_zero (R*X) h
  apply fullRank_of_minor X (TP.index I)
  intro hz
  apply hI
  rw [rowChangeMinor]
  change R.det * (X.submatrix id (TP.index I)).det = 0
  rw [hz, mul_zero]

lemma even_frame_data {n m : ℕ} (hm : 1≤m) (h : 2*m≤n) :
    FullRowRank (karp (2*m) n) ∧
    SamePlane (firstColumns (evenFourier n) h).transpose (karp (2*m) n) := by
  let R : Matrix (Fin (2*m)) (Fin (2*m)) ℝ := Matrix.diagonal (fun _ => Real.sqrt (2/n))
  have hR : R.det ≠ 0 := by
    dsimp [R]
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro a _
    have hn : 0<(n : ℝ) := by exact_mod_cast (show 0<n by omega)
    exact Real.sqrt_ne_zero'.mpr (by positivity)
  have he : (firstColumns (evenFourier n) h).transpose = R * karp (2*m) n := by
    rw [karp_even_frame h]
    ext a j
    simp [R, Matrix.diagonal_mul]
  have hQ := orthonormal_fullRank _ (evenFourier_top hm h).2.1
  rw [he] at hQ
  exact ⟨fullRank_of_rowChange _ R hQ, he ▸ samePlane_rowChange _ R hR⟩

lemma odd_frame_data {n m : ℕ} (hm : 1≤m) (h : 2*m≤n-1) :
    FullRowRank (karp (2*m+1) n) ∧
    SamePlane (lineFrame (ones n) (firstColumns (oddFourier n) h)).transpose (karp (2*m+1) n) := by
  let R : Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℝ :=
    Matrix.diagonal (fun a => if a.val=0 then 1/Real.sqrt n else Real.sqrt (2/n))
  have hn : 0<(n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hR : R.det ≠ 0 := by
    dsimp [R]
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro a _
    dsimp
    split_ifs <;> positivity
  have he := karp_odd_frame h
  have hp : columnsPerp (ones n) (firstColumns (oddFourier n) h) := fun c => oddFourier_perp n (Fin.castLE h c)
  have hg : ones n ≠ 0 := by
    intro hz
    have hh := congrFun hz ⟨0,by omega⟩
    simpa [ones] using hh
  have hQ := orthonormal_fullRank _ (lineFrame_orthonormal _ hg _ (oddFourier_top hm h).2.1 hp)
  rw [he] at hQ
  exact ⟨fullRank_of_rowChange _ R hQ, he ▸ samePlane_rowChange _ R hR⟩

lemma even_max {n m : ℕ} (hm : 1≤m) (h : 2*m≤n)
    (X : Matrix (Fin (2*m)) (Fin n) ℝ) (hX : FullRowRank X) :
    part X ≤ cyclicValue (2*m) n ∧ (part X = cyclicValue (2*m) n ↔ SamePlane X (karp (2*m) n)) := by
  have ht := weighted_even (ones n) (by intro a; exact zero_lt_one) hm h _ (evenFourier_top hm h) X hX
  rw [weightedPart_ones, even_value hm h] at ht
  have hp := (even_frame_data hm h).2
  unfold SamePlane at hp ht ⊢
  rwa [hp] at ht

lemma odd_max {n m : ℕ} (hm : 1≤m) (h : 2*m≤n-1)
    (X : Matrix (Fin (2*m+1)) (Fin n) ℝ) (hX : FullRowRank X) :
    part X ≤ cyclicValue (2*m+1) n ∧ (part X = cyclicValue (2*m+1) n ↔ SamePlane X (karp (2*m+1) n)) := by
  have ht := weighted_odd (ones n) (by intro a; exact zero_lt_one) hm (by omega) _ (oddFourier_top hm h) X hX
  rw [weightedPart_ones, normSq_ones, odd_value hm h] at ht
  have hp := (odd_frame_data hm h).2
  unfold SamePlane at hp ht ⊢
  rwa [hp] at ht
end CyclicPoint.Layer6
