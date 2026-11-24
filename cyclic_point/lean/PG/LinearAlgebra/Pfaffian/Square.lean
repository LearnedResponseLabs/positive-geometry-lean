/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.Pfaffian.Rectangular
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Basic
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {R : Type*} [CommRing R]

lemma det_isolated_pair {n : ℕ} (C : Matrix (Fin (n+2)) (Fin (n+2)) R)
    (h0 : ∀ j, j ≠ 1 → C 0 j = 0) (h1 : ∀ j, j ≠ 0 → C 1 j = 0) :
    C.det = - C 0 1 * C 1 0 *
      (C.submatrix (fun i : Fin n => i.succ.succ) (fun i => i.succ.succ)).det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (1 : Fin (n+2))]
  · have hm : (C.submatrix Fin.succ (1 : Fin (n+2)).succAbove).det =
        C 1 0 * (C.submatrix (fun i : Fin n => i.succ.succ) (fun i => i.succ.succ)).det := by
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n+1))]
      · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply,
          Fin.succ_zero_eq_one, Fin.succ_succAbove_zero, Matrix.submatrix_submatrix]
        congr 2

      · intro j _ hj
        have hj' : (1 : Fin (n+2)).succAbove j ≠ 0 := by
          intro he
          apply hj
          have hh : (1 : Fin (n+2)).succAbove (0 : Fin (n+1)) = 0 := by rfl
          exact Fin.succAbove_right_injective (he.trans hh.symm)
        simp [Matrix.submatrix_apply, h1 _ hj', Fin.succ_zero_eq_one]
      · simp
    rw [hm]
    norm_num
    ring
  · intro j _ hj
    rw [h0 j hj]
    simp
  · simp

lemma pf_isolated_pair {m : ℕ} (C : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) R)
    (h0 : ∀ j, j ≠ 1 → C 0 j = 0) :
    pf C = C 0 1 * pf (C.submatrix (pfDelete (0 : Fin (2*m+1))) (pfDelete 0)) := by
  rw [pf_expand, Finset.sum_eq_single (0 : Fin (2*m+1))]
  · simp [pfPartner]
  · intro j _ hj
    have hp : pfPartner j ≠ 1 := by
      intro h
      apply hj
      apply Fin.ext
      have := congrArg Fin.val h
      simp only [pfPartner, Fin.val_one, Fin.val_zero] at this ⊢
      omega
    simp [h0 _ hp]
  · simp

lemma square_of_isolated_pair {m : ℕ}
    (ih : ∀ B : Matrix (Fin (2*m)) (Fin (2*m)) R, IsAlt B → pf B ^ 2 = B.det)
    (C : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) R) (hC : IsAlt C)
    (h0 : ∀ j, j ≠ 1 → C 0 j = 0) (h1 : ∀ j, j ≠ 0 → C 1 j = 0) :
    pf C ^ 2 = C.det := by
  rw [pf_isolated_pair C h0, mul_pow, ih _ (isAlt_submatrix C hC _ (pfDelete_strictMono _).injective)]
  let e : Fin (2*m+2) ≃ Fin (2*(m+1)) := finCongr (by omega)
  have hd := det_isolated_pair (C.submatrix e e)
    (fun j hj => h0 (e j) (by intro hh; apply hj; exact Fin.ext (congrArg Fin.val hh)))
    (fun j hj => h1 (e j) (by intro hh; apply hj; exact Fin.ext (congrArg Fin.val hh)))
  rw [Matrix.det_submatrix_equiv_self] at hd
  have he : (C.submatrix e e).submatrix (fun i : Fin (2*m) => i.succ.succ)
      (fun i => i.succ.succ) = C.submatrix (pfDelete 0) (pfDelete 0) := by
    ext i j
    simp only [Matrix.submatrix_apply, pfDelete, Fin.not_lt_zero, ite_false]
    congr 1 <;> apply Fin.ext <;> rfl
  rw [he] at hd
  change C.det = -C 0 1 * C 1 0 * _ at hd
  rw [alt_entry hC 0 1] at hd
  rw [hd]
  ring
lemma square_pivot [IsDomain R] {m : ℕ}
    (ih : ∀ B : Matrix (Fin (2*m)) (Fin (2*m)) R, IsAlt B → pf B ^ 2 = B.det)
    (A : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) R) (hA : IsAlt A)
    (ha : A 0 1 ≠ 0) : pf A ^ 2 = A.det := by
  classical
  let E : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) R := fun i j =>
    if i = 0 ∨ i = 1 then (1 : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) R) i j else
      A 0 1 * (1 : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) R) i j + A 1 i * (1 : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) R) 0 j -
        A 0 i * (1 : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) R) 1 j
  have hE0 : E 0 = (1 : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) R) 0 := by funext j; simp [E]
  have hE1 : E 1 = (1 : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) R) 1 := by funext j; simp [E]
  have hEA0 (j) : (E*A) 0 j = A 0 j := by
    simp [Matrix.mul_apply, hE0, Matrix.one_apply]
  have hEA1 (j) : (E*A) 1 j = A 1 j := by
    simp [Matrix.mul_apply, hE1, Matrix.one_apply]
  let C := E*A*E.transpose
  have hC0 (j) (hj : j ≠ 1) : C 0 j = 0 := by
    dsimp [C]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    change (∑ k, (∑ l, E 0 l * A l k) * E j k) = 0
    simp only [← Matrix.mul_apply, hEA0]
    by_cases hj0 : j = 0
    · subst j
      simp [hE0, Matrix.one_apply, hA.2]
    · simp [E, hj0, hj, Matrix.one_apply, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hA.2]
      ring
  have hC1 (j) (hj : j ≠ 0) : C 1 j = 0 := by
    dsimp [C]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    change (∑ k, (∑ l, E 1 l * A l k) * E j k) = 0
    simp only [← Matrix.mul_apply, hEA1]
    by_cases hj1 : j = 1
    · subst j
      simp [hE1, Matrix.one_apply, hA.2]
    · simp [E, hj1, hj, Matrix.one_apply, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hA.2, alt_entry hA 0 1]
      ring
  have hEt : E.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    have hne : i ≠ j := ne_of_lt hij
    by_cases hi : i = 0 ∨ i = 1
    · simp [E, hi, Matrix.one_apply, hne]
    · have hj0 : (0 : Fin (2*(m+1))) ≠ j := by intro h; subst j; exact (not_lt_zero hij)
      have hj1 : (1 : Fin (2*(m+1))) ≠ j := by
        intro h
        have := Fin.lt_def.mp hij
        simp only [← h, Fin.val_one] at this
        have hi0 : i = 0 := Fin.ext (by simpa only [Fin.val_zero] using (show i.val = 0 by omega))
        exact hi (Or.inl hi0)
      simp [E, hi, Matrix.one_apply, hne, hj0, hj1]
  have hEd : E.det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular E hEt]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases hi0 : i = 0
    · subst i; simp [E]
    by_cases hi1 : i = 1
    · subst i; simp [E]
    simpa [E, hi0, hi1, Ne.symm hi0, Ne.symm hi1, Matrix.one_apply] using ha
  have hc := square_of_isolated_pair ih C (isAlt_congr A hA E) hC0 hC1
  dsimp [C] at hc
  rw [pf_congr A hA E, mul_pow, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hc
  apply mul_left_cancel₀ (pow_ne_zero 2 hEd)
  calc
    E.det^2 * pf A^2 = E.det * A.det * E.det := hc
    _ = E.det^2 * A.det := by ring

theorem pf_sq_domain [IsDomain R] {m : ℕ}
    (A : Matrix (Fin (2*m)) (Fin (2*m)) R) (hA : IsAlt A) : pf A ^ 2 = A.det := by
  classical
  induction m with
  | zero => simp [pf, Matrix.det_fin_zero]
  | succ m ih =>
    by_cases hz : ∀ j, A 0 j = 0
    · rw [pf_expand, Matrix.det_eq_zero_of_row_eq_zero 0 hz]
      simp [hz]
    · obtain ⟨j, hj⟩ := not_forall.mp hz
      have hj0 : j ≠ 0 := by intro he; subst j; exact hj (hA.2 0)
      let σ : Equiv.Perm (Fin (2*(m+1))) := Equiv.swap 1 j
      have hs0 : σ 0 = 0 := by
        apply Equiv.swap_apply_of_ne_of_ne
        · exact Fin.zero_ne_one
        · exact hj0.symm
      have hs1 : σ 1 = j := Equiv.swap_apply_left _ _
      have hs := square_pivot (fun B hB => ih B hB) (A.submatrix σ σ)
        (isAlt_submatrix A hA σ σ.injective)
        (by simpa only [Matrix.submatrix_apply, hs0, hs1] using hj)
      rw [pf_submatrix_perm A hA σ, Matrix.det_submatrix_equiv_self] at hs
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hp | hp
      · simpa [hp] using hs
      · simpa [hp] using hs

theorem pf_sq {m : ℕ} (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (hA : IsAlt A) : pf A ^ 2 = A.det := by
  classical
  let G : Matrix (Fin (2*m)) (Fin (2*m)) (MvPolynomial (Fin (2*m) × Fin (2*m)) ℤ) :=
    fun i j => if i < j then MvPolynomial.X (i,j) else
      if j < i then -MvPolynomial.X (j,i) else 0
  have hG : IsAlt G := by
    constructor
    · apply Matrix.ext
      intro i j
      change G j i = -G i j
      by_cases hij : i < j
      · simp [G, hij, not_lt_of_ge hij.le]
      by_cases hji : j < i
      · simp [G, hij, hji]
      · simp [G, hij, hji]
    · intro i; simp [G]
  let f : MvPolynomial (Fin (2*m) × Fin (2*m)) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij => A ij.1 ij.2)
  have hmap : G.map f = A := by
    ext i j
    change f (G i j) = A i j
    by_cases hij : i < j
    · simp [Matrix.map_apply, G, hij, f]
    by_cases hji : j < i
    · simp [Matrix.map_apply, G, hij, hji, f, alt_entry hA i j]
    · have he : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      simp [Matrix.map_apply, G, f, hA.2]
  have h := congrArg f (pf_sq_domain G hG)
  rw [map_pow, ← pf_map f G, RingHom.map_det] at h
  change pf (G.map f)^2 = (G.map f).det at h
  simpa only [hmap] using h

end PG.LinearAlgebra
