/- SPDX-License-Identifier: Apache-2.0
Coordinate argument adapted from the accepted Layer3.EvenExist, preserving strict separation. -/
import CyclicPoint.Layer6.EvenOrtho
import CyclicPoint.Layer6.OddOrtho
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6
lemma coordinate_embedding_top {n r : ℕ} (d : Fin n → ℝ) (e : Fin r → Fin n) (hinj : Function.Injective e)
    (horder : ∀ i ∈ Set.range e, ∀ j ∉ Set.range e, d j < d i) :
    IsTopEigenspace (Matrix.diagonal d)
      ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (e)) := by
  classical
  let E := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (e)
  have hcol : ∀ a, E.mulVec (Pi.single a 1) = Pi.single (e a) 1 := by
    intro a
    ext i
    simp [E, Matrix.mulVec_single_one, Matrix.submatrix_apply, Matrix.one_apply,
      Matrix.col_apply, Pi.single_apply, eq_comm]
  refine ⟨Matrix.isSymm_diagonal d, ?_, ?_, ?_⟩
  · change E.transpose * E = 1
    ext a b
    simp [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, hinj.eq_iff]
  · refine ⟨Matrix.diagonal (fun a => d (e a)), ?_⟩
    ext i a
    simp [E, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.submatrix_apply,
      Matrix.one_apply]
    split_ifs <;> simp_all
  · intro y hy x hx hy0 hx0
    have hxs : ∀ i ∈ Set.range e, x i = 0 := by
      intro i hi
      obtain ⟨a,ha'⟩ := hi
      have hh := hx (E.mulVec (Pi.single a 1)) ⟨_,rfl⟩
      rw [hcol, dotProduct_single_one, ha'] at hh
      exact hh
    have hys : ∀ i ∉ Set.range e, y i = 0 := by
      intro i hi
      obtain ⟨v,rfl⟩ := hy
      change ∑ a, E i a * v a = 0
      apply Finset.sum_eq_zero
      intro a _
      have hne : i ≠ e a := by
        intro he
        exact hi ⟨a,he.symm⟩
      simp [E, Matrix.submatrix_apply, Matrix.one_apply, hne]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy0
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx0
    have hi' : i ∈ Set.range e := by
      by_contra hh
      exact hi (hys i hh)
    have hj' : j ∉ Set.range e := fun hh => hj (hxs j hh)
    have hterm : ∀ a b, 0 ≤ (d a-d b) * (y a*y a) * (x b*x b) := by
      intro a b
      by_cases ha : a ∈ Set.range e
      · by_cases hb : b ∈ Set.range e
        · simp [hxs b hb]
        · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (horder a ha b hb).le)
            (mul_self_nonneg _)) (mul_self_nonneg _)
      · simp [hys a ha]
    have hp : 0 < ∑ a, ∑ b, (d a-d b) * (y a*y a) * (x b*x b) := by
      apply Finset.sum_pos'
      · intro a _; exact Finset.sum_nonneg (fun b _ => hterm a b)
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        apply Finset.sum_pos'
        · intro b _; exact hterm i b
        · refine ⟨j, Finset.mem_univ _, ?_⟩
          exact mul_pos (mul_pos (sub_pos.mpr (horder i hi' j hj'))
            (mul_self_pos.mpr hi)) (mul_self_pos.mpr hj)
    have he : (∑ a, ∑ b, (d a-d b) * (y a*y a) * (x b*x b)) =
        quadratic (Matrix.diagonal d) y * dotProduct x x -
        quadratic (Matrix.diagonal d) x * dotProduct y y := by
      simp only [quadratic, dotProduct, Matrix.mulVec_diagonal]
      calc
        _ = ∑ a, (((d a * (y a*y a)) * ∑ b, x b*x b) -
            ((y a*y a) * ∑ b, d b*(x b*x b))) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro b _
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          congr 1 <;> simp only [← mul_assoc, mul_comm, mul_left_comm, mul_assoc]
    rw [he] at hp
    linarith

lemma selection_top {n r : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Orthonormal U) (d : Fin n → ℝ)
    (heig : ∀ c, A.mulVec (fun j => U j c) = d c • (fun j => U j c))
    (e : Fin r → Fin n) (hinj : Function.Injective e)
    (horder : ∀ i ∈ Set.range e, ∀ j ∉ Set.range e, d j < d i) :
    IsTopEigenspace A (U.submatrix id e) := by
  have hUt : U*U.transpose=1 := mul_eq_one_comm.mp hU
  have hAU : A*U=U*Matrix.diagonal d := by
    ext i c
    rw [Matrix.mul_diagonal]
    change (∑ j, A i j * U j c) = U i c * d c
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun (heig c) i
  have hdiag : U.transpose*A*U = Matrix.diagonal d := by
    rw [Matrix.mul_assoc, hAU, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hback : U*Matrix.diagonal d*U.transpose=A := by
    rw [← hdiag]
    calc
      _ = (U*U.transpose)*A*(U*U.transpose) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hUt]; simp
  have ht := top_conjugate (Matrix.diagonal d) U.transpose
    (by simpa [Layer3.Orthonormal] using hUt)
    ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id e)
    (coordinate_embedding_top d e hinj horder)
  have hf : U*(1 : Matrix (Fin n) (Fin n) ℝ).submatrix id e = U.submatrix id e := by
    simpa using Matrix.mul_submatrix_one (Equiv.refl (Fin n)) e U
  simpa only [Matrix.transpose_transpose, hback, hf] using ht

theorem evenFourier_top {n m : ℕ} (hm : 1 ≤ m) (h : 2*m ≤ n) :
    IsTopEigenspace (gram (weightedSign (ones n))) (firstColumns (evenFourier n) h) := by
  rw [weightedSign_ones]
  apply selection_top _ (evenFourier n) (evenFourier_orthonormal n)
    (fun c => evenPairs n (c.val/2)^2) even_col_gram (Fin.castLE h) (Fin.castLE_injective h)
  rintro i ⟨a,rfl⟩ j hj
  have hj' : 2*m ≤ j.val := by
    by_contra hh
    apply hj
    exact ⟨⟨j.val,by omega⟩,rfl⟩
  apply evenPairs_sq_lt
  · have := a.isLt
    change a.val/2 < j.val/2
    omega
  · have := j.isLt
    omega

theorem oddFourier_top {n m : ℕ} (hm : 1 ≤ m) (h : 2*m ≤ n-1) :
    IsTopEigenspace (gram (compressed (ones n))) (firstColumns (oddFourier n) h) := by
  cases n with
  | zero => omega
  | succ n =>
    let U := lineFrame (ones (n+1)) (oddFourier (n+1))
    let d : Fin (n+1) → ℝ := Fin.cons 0 (fun c => oddPairs (n+1) (c.val/2)^2)
    let e : Fin (2*m) → Fin (n+1) := fun a => (Fin.castLE h a).succ
    have hU : Orthonormal U := (oddFourier_frame (n+1) (by omega)).1
    have heig : ∀ c, (gram (compressed (ones (n+1)))).mulVec (fun j => U j c) =
        d c • (fun j => U j c) := by
      intro c
      refine Fin.cases ?_ (fun b => ?_) c
      · have he : (fun j => U j 0) = (1/Real.sqrt (n+1 : ℕ)) • ones (n+1) := by
          funext j
          simp [U, lineFrame, ones, div_eq_mul_inv]
        rw [he]
        simp [d, gram, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, compressed_kills]
      · simpa only [U, lineFrame, d, Fin.cons_succ] using odd_col_gram b
    have hinj : Function.Injective e := by
      intro a b hab
      apply Fin.ext
      have hv := congrArg Fin.val hab
      dsimp [e] at hv
      omega
    have hord : ∀ i ∈ Set.range e, ∀ j ∉ Set.range e, d j < d i := by
      rintro i ⟨a,rfl⟩ j hj
      revert hj
      refine Fin.cases ?_ (fun b => ?_) j <;> intro hj
      · change 0 < oddPairs (n+1) (a.val/2)^2
        have ha : a.val/2 < ((n+1)-1)/2 := by have := a.isLt; omega
        exact sq_pos_of_pos ((oddPairs_order (n+1)).1 _ ha)
      · have hb : 2*m ≤ b.val := by
          by_contra hh
          apply hj
          exact ⟨⟨b.val,by omega⟩,rfl⟩
        change oddPairs (n+1) (b.val/2)^2 < oddPairs (n+1) (a.val/2)^2
        apply oddPairs_sq_lt
        · have := a.isLt
          omega
        · have := b.isLt
          omega
    have ht := selection_top _ U hU d heig e hinj hord
    exact ht
end CyclicPoint.Layer6
