/- SPDX-License-Identifier: Apache-2.0
Port of TP.CyclicShift's signed minor identity, specialized to the frozen real shift.
The sorted index, rotation direction and determinant permutation sign are unchanged. -/
import CyclicPoint.Layer5.Defs
import Mathlib.Tactic
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer5
variable {n : ℕ}
def rotateSet (J : Finset (Fin n)) : Finset (Fin n) := J.map (finRotate n).toEmbedding
theorem val_finRotate (i : Fin n) :
    ((finRotate n i : Fin n) : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last m
    · subst h; simp
    · have : (i : ℕ) < m := Fin.val_lt_last h
      rw [if_neg h, if_neg (by omega)]

theorem val_finRotate_symm (i : Fin n) :
    (((finRotate n).symm i : Fin n) : ℕ) = if (i : ℕ) = 0 then n - 1 else (i : ℕ) - 1 := by
  have hi := i.isLt
  set j := (finRotate n).symm i with hj
  have hji : finRotate n j = i := by rw [hj, Equiv.apply_symm_apply]
  have hv := val_finRotate j
  rw [hji] at hv
  have := j.isLt
  split_ifs at hv ⊢ <;> omega

theorem index_eq_orderEmbOfFin {k : ℕ} (s : Bases n k) :
    TP.index s = ⇑(s.1.orderEmbOfFin s.2) := rfl

theorem index_strictMono' {k : ℕ} (s : Bases n k) : StrictMono (TP.index s) := by
  rw [index_eq_orderEmbOfFin]; exact (s.1.orderEmbOfFin s.2).strictMono

theorem index_mem {k : ℕ} (s : Bases n k) (i : Fin k) : TP.index s i ∈ s.1 := by
  rw [index_eq_orderEmbOfFin]; exact Finset.orderEmbOfFin_mem _ _ _

theorem index_unique {k : ℕ} (s : Bases n k) {f : Fin k → Fin n} (hf : ∀ i, f i ∈ s.1)
    (hm : StrictMono f) : TP.index s = f := by
  rw [index_eq_orderEmbOfFin]; exact (Finset.orderEmbOfFin_unique s.2 hf hm).symm

theorem card_rotateSet (J : Finset (Fin n)) : (rotateSet J).card = J.card :=
  Finset.card_map _

theorem mem_rotateSet {J : Finset (Fin n)} {x : Fin n} :
    x ∈ rotateSet J ↔ (finRotate n).symm x ∈ J := Finset.mem_map_equiv

/-! ### The minor identity -/

theorem maxMinor_twShift {k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (J : Finset (Fin n)) : TP.maxMinor (twistedShift A) J = TP.maxMinor A (rotateSet J) := by
  unfold TP.maxMinor
  by_cases hJ : J.card = k
  · have hJ' : (rotateSet J).card = k := by rw [card_rotateSet]; exact hJ
    rw [dif_pos hJ, dif_pos hJ']
    set idx := TP.index (⟨J, hJ⟩ : Bases n k) with hidxdef
    have hmono : StrictMono idx := index_strictMono' _
    have hmem : ∀ i, idx i ∈ J := index_mem _
    have hfac : (twistedShift A).submatrix id idx =
        (A.submatrix id (finRotate n ∘ idx)) * Matrix.diagonal
          (fun i => if ((idx i : Fin n) : ℕ) + 1 = n then (-1 : ℝ) ^ (k - 1) else 1) := by
      ext a i
      simp only [Matrix.submatrix_apply, twistedShift, Matrix.of_apply, Matrix.mul_diagonal,
        Function.comp_apply, id]
      ring
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
    by_cases hlast : ∃ j ∈ J, (j : ℕ) + 1 = n
    · obtain ⟨j₀, hj₀J, hj₀⟩ := hlast
      have hk : k ≠ 0 := by
        intro h0; rw [h0] at hJ
        exact Finset.notMem_empty j₀ (Finset.card_eq_zero.mp hJ ▸ hj₀J)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      -- the last sorted column is `n - 1`
      have hlastidx : idx (Fin.last m) = j₀ := by
        have : j₀ ∈ Set.range idx := by
          rw [hidxdef, index_eq_orderEmbOfFin, Finset.range_orderEmbOfFin]; exact hj₀J
        obtain ⟨i, hi⟩ := this
        by_cases hil : i = Fin.last m
        · rw [← hil, hi]
        · have hlt : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) hil
          have h1 := hmono hlt
          rw [hi, Fin.lt_def] at h1
          have := (idx (Fin.last m)).isLt
          omega
      have hval_ne : ∀ i, i ≠ Fin.last m → (idx i : ℕ) + 1 ≠ n := by
        intro i hil
        have hlt : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) hil
        have h1 := hmono hlt
        rw [hlastidx, Fin.lt_def] at h1
        omega
      have hprod : (∏ i, (fun i => if ((idx i : Fin n) : ℕ) + 1 = n then
          (-1 : ℝ) ^ (m.succ - 1) else 1) i) = (-1 : ℝ) ^ m := by
        rw [Finset.prod_eq_single (Fin.last m)]
        · simp only [hlastidx, hj₀, if_true, Nat.succ_sub_one]
        · intro b _ hb
          rw [if_neg (hval_ne b hb)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcval : ∀ i : Fin (m + 1), (((finRotate (m + 1)).symm i : Fin (m + 1)) : ℕ) =
          if (i : ℕ) = 0 then m else (i : ℕ) - 1 := by
        intro i
        rw [val_finRotate_symm]
        simp
      have hidx' : TP.index (⟨rotateSet J, hJ'⟩ : Bases n (m + 1)) =
          finRotate n ∘ idx ∘ (finRotate (m + 1)).symm := by
        apply index_unique
        · intro i
          rw [mem_rotateSet]
          simp only [Function.comp_apply, Equiv.symm_apply_apply]
          exact hmem _
        · intro a b hab
          rw [Fin.lt_def] at hab ⊢
          simp only [Function.comp_apply]
          rw [val_finRotate, val_finRotate]
          have hca := hcval a
          have hcb := hcval b
          have hb0 : (b : ℕ) ≠ 0 := by omega
          rw [if_neg hb0] at hcb
          have hcbl : (finRotate (m + 1)).symm b ≠ Fin.last m := by
            intro h
            have h1 := congrArg Fin.val h
            rw [Fin.val_last, hcb] at h1
            have := b.isLt
            omega
          rw [if_neg (hval_ne _ hcbl)]
          by_cases ha0 : (a : ℕ) = 0
          · have hcal : (finRotate (m + 1)).symm a = Fin.last m := by
              apply Fin.ext; rw [hca, if_pos ha0, Fin.val_last]
            rw [hcal, hlastidx, if_pos hj₀]
            omega
          · rw [if_neg ha0] at hca
            have hcal : (finRotate (m + 1)).symm a ≠ Fin.last m := by
              intro h
              have h1 := congrArg Fin.val h
              rw [Fin.val_last, hca] at h1
              have := a.isLt
              omega
            rw [if_neg (hval_ne _ hcal)]
            have hlt : (finRotate (m + 1)).symm a < (finRotate (m + 1)).symm b := by
              rw [Fin.lt_def, hca, hcb]; omega
            have := hmono hlt
            rw [Fin.lt_def] at this
            omega
      rw [hprod, hidx']
      have hsub : A.submatrix id (finRotate n ∘ idx ∘ (finRotate (m + 1)).symm) =
          (A.submatrix id (finRotate n ∘ idx)).submatrix id (finRotate (m + 1)).symm := rfl
      rw [hsub, Matrix.det_permute', Equiv.Perm.sign_symm, sign_finRotate]
      push_cast
      ring
    · push Not at hlast
      have hprod : (∏ i, (fun i => if ((idx i : Fin n) : ℕ) + 1 = n then
          (-1 : ℝ) ^ (k - 1) else 1) i) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        rw [if_neg (hlast _ (hmem i))]
      have hidx' : TP.index (⟨rotateSet J, hJ'⟩ : Bases n k) = finRotate n ∘ idx := by
        apply index_unique
        · intro i
          rw [mem_rotateSet]
          simp only [Function.comp_apply, Equiv.symm_apply_apply]
          exact hmem _
        · intro a b hab
          have h1 := hmono hab
          rw [Fin.lt_def] at h1 ⊢
          simp only [Function.comp_apply]
          rw [val_finRotate, val_finRotate, if_neg (hlast _ (hmem a)),
            if_neg (hlast _ (hmem b))]
          omega
      rw [hprod, mul_one, hidx']
  · rw [dif_neg hJ, dif_neg (by rw [card_rotateSet]; exact hJ)]


end CyclicPoint.Layer5
