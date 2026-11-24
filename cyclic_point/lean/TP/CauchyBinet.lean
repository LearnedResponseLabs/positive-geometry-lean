/-
Copyright (c) 2026 Rizwan Gulzar Mir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rizwan Gulzar Mir
-/
/- Ported 2026-10-08 from Mathlib pull request 44209
   (https://github.com/leanprover-community/mathlib4/pull/44209), which adds the Cauchy–Binet formula. Changes:
   the project namespace; the unused dimension assumption is removed in the core lemma; the exact original
   signature is exported as `det_mul_eq_sum_det_submatrix`, so that the upstream lemma can replace it.
   Restructured 2026-10-20 into four named steps, with the sum over `Subset n m` (`cauchyBinet_subsets`) as the
   main form. -/
import TP.Defs
import Mathlib.Tactic.Ring

open Finset

namespace TP

variable {R : Type*} [CommRing R] {m n : ℕ}

/-! ## Cauchy–Binet in four steps

For `A` an `m × n` matrix and `B` an `n × m` matrix:
1. `det_mul_eq_sum_rowChoices`: each row of `A * B` is `∑ k, A i k • B k`, and the determinant is multilinear in its
   rows, so `det (A * B) = ∑ r, (∏ i, A i (r i)) * det (rows r of B)` over all maps `r : Fin m → Fin n`;
2. `det_rows_eq_zero_of_not_injective`: a map `r` that repeats a row of `B` contributes nothing;
3. `sum_eq_sum_subsets_perms`: every injective `r` is `index I ∘ τ` for exactly one `m`-element set `I` and one
   permutation `τ` (`index I` lists `I` in increasing order);
4. `sum_perms_eq_det_mul_det`: reordering the rows of `B` by `τ` multiplies its determinant by `sign τ`, and the sum
   over `τ` that remains is Leibniz's formula for the minor of `A` in the columns `I`. -/

namespace CauchyBinet

/-- **Step 1.** Expand `det (A * B)` by multilinearity in the rows: one term for each choice `r i` of a row of `B`
for every row `i`. -/
theorem det_mul_eq_sum_rowChoices (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det = ∑ r : Fin m → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
  have hrow : (fun i => (A * B) i) = fun i => ∑ k : Fin n, A i k • B k := by
    funext i j
    simp [Matrix.mul_apply, smul_eq_mul]
  calc (A * B).det = Matrix.detRowAlternating (fun i => ∑ k : Fin n, A i k • B k) := by
        rw [← hrow]; rfl
    _ = ∑ r : Fin m → Fin n, Matrix.detRowAlternating (fun i => A i (r i) • B (r i)) :=
        MultilinearMap.map_sum _ _
    _ = ∑ r : Fin m → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
        refine sum_congr rfl fun r _ => ?_
        rw [Matrix.detRowAlternating.map_smul_univ, smul_eq_mul]
        rfl

/-- **Step 2.** If `r` takes some row of `B` twice, the matrix of rows `r` has two equal rows. -/
theorem det_rows_eq_zero_of_not_injective (B : Matrix (Fin n) (Fin m) R) {r : Fin m → Fin n}
    (hr : ¬ Function.Injective r) : (B.submatrix r id).det = 0 := by
  obtain ⟨p, q, hpq, hne⟩ := Function.not_injective_iff.mp hr
  exact Matrix.det_zero_of_row_eq hne (by ext j; simp [hpq])

private theorem index_injective (I : Subset n m) : Function.Injective (index I) :=
  fun _ _ h => (I.1.orderIsoOfFin I.2).injective (Subtype.ext h)

private theorem index_mem (I : Subset n m) (i : Fin m) : index I i ∈ I.1 :=
  (I.1.orderIsoOfFin I.2 i).2

/-- The labels of `index I ∘ τ` are exactly `I`. -/
private theorem image_index_comp (I : Subset n m) (τ : Equiv.Perm (Fin m)) :
    univ.image (index I ∘ τ) = I.1 := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact index_mem I (τ i)
  · rw [card_image_of_injective _ ((index_injective I).comp τ.injective), card_univ, Fintype.card_fin, I.2]

/-- **Step 3.** A sum over maps `r : Fin m → Fin n` of a quantity that vanishes when `r` is not injective is a sum
over `m`-element sets `I` and permutations `τ`, by `r = index I ∘ τ`. -/
theorem sum_eq_sum_subsets_perms (F : (Fin m → Fin n) → R)
    (hF : ∀ r, ¬ Function.Injective r → F r = 0) :
    ∑ r, F r = ∑ I : Subset n m, ∑ τ : Equiv.Perm (Fin m), F (index I ∘ τ) := by
  rw [← sum_filter_of_ne (p := Function.Injective) fun r _ h => by_contra fun hr => h (hF r hr),
    ← Fintype.sum_prod_type']
  symm
  refine sum_bij (fun x _ => index x.1 ∘ x.2) (fun x _ => ?_) (fun x _ y _ h => ?_) (fun r hr => ?_)
    (fun _ _ => rfl)
  · exact mem_filter.mpr ⟨mem_univ _, (index_injective x.1).comp x.2.injective⟩
  · -- the image fixes `I`, then injectivity of `index I` fixes `τ`
    have hI : x.1 = y.1 := Subtype.ext (by rw [← image_index_comp x.1 x.2, ← image_index_comp y.1 y.2, h])
    obtain ⟨I, τ⟩ := x
    obtain ⟨J, σ⟩ := y
    obtain rfl : I = J := hI
    refine Prod.ext rfl (Equiv.ext fun i => index_injective I (congrFun h i))
  · -- an injective `r` lists the set of its values, `I`, in the order `τ`
    have hr' : Function.Injective r := (mem_filter.mp hr).2
    let I : Subset n m := ⟨univ.image r, by rw [card_image_of_injective _ hr', card_univ, Fintype.card_fin]⟩
    let e := I.1.orderIsoOfFin I.2
    let g : Fin m → Fin m := fun i => e.symm ⟨r i, mem_image_of_mem r (mem_univ i)⟩
    have hg : Function.Injective g := fun i j h => hr' (by simpa using congrArg Subtype.val (e.symm.injective h))
    refine ⟨(I, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)), mem_univ _, funext fun i => ?_⟩
    simp [index, I, e, g]

/-- **Step 4.** Reordering the rows `index I` of `B` by `τ` multiplies the determinant by `sign τ`; what remains is
Leibniz's formula for the minor of `A` in the columns `I`. -/
theorem sum_perms_eq_det_mul_det (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (I : Subset n m) :
    ∑ τ : Equiv.Perm (Fin m), (∏ i, A i (index I (τ i))) * (B.submatrix (index I ∘ τ) id).det =
      (A.submatrix id (index I)).det * (B.submatrix (index I) id).det := by
  have hB (τ : Equiv.Perm (Fin m)) : (B.submatrix (index I ∘ τ) id).det =
      Equiv.Perm.sign τ * (B.submatrix (index I) id).det :=
    Matrix.det_permute τ (B.submatrix (index I) id)
  rw [← Matrix.det_transpose (A.submatrix id (index I)), Matrix.det_apply', sum_mul]
  refine sum_congr rfl fun τ _ => ?_
  rw [hB]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id]
  ring

end CauchyBinet

open CauchyBinet in
/-- **The Cauchy–Binet formula**, summed over the `m`-element sets of columns: `det (A * B)` is the sum, over `I`,
of the minor of `A` in the columns `I` times the minor of `B` in the rows `I`. -/
theorem cauchyBinet_subsets (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det = ∑ I : Subset n m, (A.submatrix id (index I)).det * (B.submatrix (index I) id).det := by
  rw [det_mul_eq_sum_rowChoices,
    sum_eq_sum_subsets_perms _ fun r hr => by rw [det_rows_eq_zero_of_not_injective B hr, mul_zero]]
  exact Fintype.sum_congr _ _ fun I => sum_perms_eq_det_mul_det A B I

/-- **The Cauchy–Binet formula.** For `A : Matrix (Fin m) (Fin n) R` and
`B : Matrix (Fin n) (Fin m) R` with `m ≤ n`, the determinant of `A * B` equals the sum, over
`m`-element subsets `S` of `Fin n`, of the product of the two `m × m` minors of `A` and `B`
obtained by restricting to the columns
(respectively rows) indexed by `S`. -/
theorem cauchyBinet (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det = ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
      if hS : S.card = m then
        (A.submatrix id (fun i : Fin m => (S.orderIsoOfFin hS i : Fin n))).det *
          (B.submatrix (fun i : Fin m => (S.orderIsoOfFin hS i : Fin n)) id).det
      else 0 := by
  rw [cauchyBinet_subsets, sum_subtype (p := fun S : Finset (Fin n) => S.card = m) _ (by simp)]
  exact Fintype.sum_congr _ _ fun I => by rw [dif_pos I.2]; rfl

/-- Exact replacement interface for the cached PR. -/
theorem det_mul_eq_sum_det_submatrix (_hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det = ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
      if hS : S.card = m then
        (A.submatrix id (fun i : Fin m => (S.orderIsoOfFin hS i : Fin n))).det *
          (B.submatrix (fun i : Fin m => (S.orderIsoOfFin hS i : Fin n)) id).det
      else 0 := cauchyBinet A B
end TP
