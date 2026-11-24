/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.PairPfaffian
import CyclicPoint.Layer6.Wrap
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5 PG.LinearAlgebra
namespace CyclicPoint.Layer6

lemma positive_of_signed_sum {n k : ℕ} (Q : Matrix (Fin n) (Fin k) ℝ)
    (hQ : OneStrictSign Q) (hs : 0<∑ I, plucker Q.transpose I) : PositiveMaximal Q.transpose := by
  rcases hQ with hQ | hQ
  · intro I
    simpa only [plucker_transpose] using hQ I
  · have hn : ∑ I, plucker Q.transpose I ≤ 0 :=
      Finset.sum_nonpos (fun I _ => by simpa only [plucker_transpose] using (hQ I).le)
    linarith

lemma positive_of_positive_rowChange {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) (hR : 0<R.det) (h : PositiveMaximal (R*X)) : PositiveMaximal X := by
  intro I
  have hi := h I
  rw [rowChangeMinor] at hi
  exact (mul_pos_iff_of_pos_left hR).mp hi

lemma karp_even_positive {n m : ℕ} (hm : 1≤m) (h : 2*m≤n) : PositiveMaximal (karp (2*m) n) := by
  let Q := firstColumns (evenFourier n) h
  have ht := evenFourier_top hm h
  have ho := evenPositivity (ones n) (by intro a; exact zero_lt_one) hm h Q ht
  have hs : 0<∑ I, plucker Q.transpose I := by
    have he := Layer4.even_pf_numerator (ones n) Q.transpose
    simp only [coefficient_ones, one_mul, Matrix.transpose_transpose] at he
    rw [← he, first_compression _ _ _ (evenFourier_orthonormal n) (evenFourier_eigen n) h,
      pairBlock_pf]
    apply Finset.prod_pos
    intro a ha
    exact (evenPairs_order n).1 a (by have := Finset.mem_range.mp ha; omega)
  have hp := positive_of_signed_sum Q ho hs
  rw [karp_even_frame h] at hp
  let R : Matrix (Fin (2*m)) (Fin (2*m)) ℝ := Matrix.diagonal (fun _ => Real.sqrt (2/n))
  apply positive_of_positive_rowChange _ R
  · dsimp [R]
    rw [Matrix.det_diagonal]
    apply Finset.prod_pos
    intro a _
    have hn : 0<(n : ℝ) := by exact_mod_cast (show 0<n by omega)
    positivity
  · have he : R*karp (2*m) n = Real.sqrt (2/n) • karp (2*m) n := by
      ext a j
      simp [R, Matrix.diagonal_mul]
    rwa [he]

lemma border_pf_first {m : ℕ} (A : Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℝ)
    (c : ℝ) :
    pf ((border A (Fin.cons c (fun _ => 0))).submatrix (Layer4.starIndex m) (Layer4.starIndex m)) =
      c * pf (A.submatrix Fin.succ Fin.succ) := by
  have hz : Layer4.starIndex m 0 = none := rfl
  have hp : ∀ j : Fin (2*m+1), Layer4.starIndex m (pfPartner j) = some j := by
    intro j
    change finSuccEquiv (2*m+1) ((finCongr (by omega)) (pfPartner j)) = some j
    have he : (finCongr (by omega)) (pfPartner j) = j.succ := by apply Fin.ext; rfl
    rw [he, finSuccEquiv_succ]
  have hd : ∀ j : Fin (2*m), Layer4.starIndex m (pfDelete 0 j) = some j.succ := by
    intro j
    change finSuccEquiv (2*m+1) ((finCongr (by omega)) (pfDelete 0 j)) = some j.succ
    have he : (finCongr (by omega)) (pfDelete 0 j) = j.succ.succ := by
      apply Fin.ext
      simp [pfDelete]
    rw [he, finSuccEquiv_succ]
  rw [pf_expand, Finset.sum_eq_single (0 : Fin (2*m+1))]
  · have hs : ((border A (Fin.cons c (fun _ => 0))).submatrix (Layer4.starIndex m) (Layer4.starIndex m)).submatrix
          (pfDelete 0) (pfDelete 0) = A.submatrix Fin.succ Fin.succ := by
      ext i j
      simp [Matrix.submatrix_apply, hd, border]
    simp [Matrix.submatrix_apply, hz, hp, border, hs]
  · intro j _ hj
    have he : (Fin.cons c (fun _ : Fin (2*m) => (0:ℝ)) : Fin (2*m+1) → ℝ) j = 0 := by
      revert hj
      refine Fin.cases ?_ (fun b => ?_) j <;> simp
    simp [Matrix.submatrix_apply, hz, hp, border, he]
  · simp
lemma compressed_frame_eq {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (hp : columnsPerp (ones n) Q) : Q.transpose*compressed (ones n)*Q = Q.transpose*signMatrix n*Q := by
  have hfix : Layer1.projection (ones n)*Q=Q := by
    ext i c
    have hv : ∑ j, Q j c=0 := by simpa [ones] using hp c
    exact congrFun (projection_ones_fix (fun j => Q j c) hv) i
  have hsym : (Layer1.projection (ones n)).transpose=Layer1.projection (ones n) := by
    ext i j
    simp [Layer1.projection, eq_comm, mul_comm]
  have hl : Q.transpose*Layer1.projection (ones n)=Q.transpose := by
    have he := congrArg Matrix.transpose hfix
    simpa only [Matrix.transpose_mul, hsym] using he
  unfold compressed
  rw [weightedSign_ones]
  calc
    _ = (Q.transpose*Layer1.projection (ones n))*signMatrix n*(Layer1.projection (ones n)*Q) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hl,hfix]

lemma lineFrame_sum {n m : ℕ} (Q : Matrix (Fin n) (Fin (2*m)) ℝ)
    (hp : columnsPerp (ones n) Q) :
    (lineFrame (ones n) Q).transpose.mulVec (ones n) = Fin.cons (Real.sqrt n) (fun _ => 0) := by
  funext a
  refine Fin.cases ?_ (fun b => ?_) a
  · change (∑ j : Fin n, (1/Real.sqrt (Layer1.normSq (ones n)))*(1:ℝ)) = Real.sqrt n
    simp only [normSq_ones, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simpa [div_eq_mul_inv] using (Real.div_sqrt (x:=(n : ℝ)))
  · change (∑ j, Q j b * ones n j) = 0
    simpa only [mul_comm] using hp b

lemma karp_odd_positive {n m : ℕ} (hm : 1≤m) (h : 2*m≤n-1) : PositiveMaximal (karp (2*m+1) n) := by
  let Q := firstColumns (oddFourier n) h
  let F := lineFrame (ones n) Q
  have ht := oddFourier_top hm h
  obtain ⟨hp,ho⟩ := oddPositivity (ones n) (by intro a; exact zero_lt_one) hm (by omega) Q ht
  have hs : 0<∑ I, plucker F.transpose I := by
    have he := Layer4.odd_pf_numerator (ones n) F.transpose
    simp only [coefficient_ones, one_mul, Matrix.transpose_transpose, weightedSign_ones] at he
    rw [← he]
    change 0<pf ((border (F.transpose*signMatrix n*F) (F.transpose.mulVec (ones n))).submatrix _ _)
    rw [lineFrame_sum Q hp, border_pf_first]
    have hl : (F.transpose*signMatrix n*F).submatrix Fin.succ Fin.succ = Q.transpose*signMatrix n*Q := by
      ext a b
      rfl
    rw [hl, ← compressed_frame_eq Q hp,
      first_compression _ _ _ (oddFourier_orthonormal n) (oddFourier_eigen n) h, pairBlock_pf]
    apply mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega)))
    apply Finset.prod_pos
    intro a ha
    exact (oddPairs_order n).1 a (by have := Finset.mem_range.mp ha; omega)
  have hpos := positive_of_signed_sum F ho hs
  rw [karp_odd_frame h] at hpos
  apply positive_of_positive_rowChange _ _ _ hpos
  rw [Matrix.det_diagonal]
  apply Finset.prod_pos
  intro a _
  have hn : 0<(n : ℝ) := by exact_mod_cast (show 0<n by omega)
  split_ifs <;> positivity

/-- Positivity follows from the accepted strict-sign theorem and the oriented Pfaffian sum. -/
theorem karp_positive {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : PositiveMaximal (karp k n) := by
  by_cases h1 : k=1
  · subst k
    exact karp_one_positive n
  by_cases hp : k%2=0
  · obtain ⟨m,rfl⟩ : ∃ m, k=2*m := ⟨k/2,by omega⟩
    exact karp_even_positive (by omega) hkn
  · obtain ⟨m,rfl⟩ : ∃ m, k=2*m+1 := ⟨k/2,by omega⟩
    exact karp_odd_positive (by omega) (by omega)
end CyclicPoint.Layer6
