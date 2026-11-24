/- SPDX-License-Identifier: Apache-2.0
Disjoint ordered sign minors by threshold rows and consecutive column subtraction. -/
import CyclicPoint.Layer1.Ties
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Interval.Finset.Fin
noncomputable section
open scoped BigOperators
open Classical
namespace CyclicPoint.Layer1
variable {r : ℕ}
lemma below_iff (x y : Fin r → ℤ) (hy : StrictMono y) (a b : Fin r) :
    y b < x a ↔ b.val < belowCount x y a := by
  constructor
  · intro h
    have hh : Finset.Iic b ⊆ Finset.univ.filter (fun c => y c < x a) := by
      intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (hy.monotone (Finset.mem_Iic.mp hc)) h⟩
    have := Finset.card_le_card hh
    simpa [belowCount] using this
  · intro h
    by_contra hn
    have hh : Finset.univ.filter (fun c => y c < x a) ⊆ Finset.Iio b := by
      intro c hc
      apply Finset.mem_Iio.mpr
      have hc' := (Finset.mem_filter.mp hc).2
      by_contra hcb
      have := hy.monotone (le_of_not_gt hcb)
      omega
    have hh' := Finset.card_le_card hh
    simp only [Fin.card_Iio] at hh'
    unfold belowCount at h
    omega

lemma sign_threshold (x y : Fin r → ℤ) (hy : StrictMono y)
    (hd : ∀ a b, x a ≠ y b) (a b : Fin r) :
    orderedSign x y a b = if b.val < belowCount x y a then -1 else 1 := by
  have h := below_iff x y hy a b
  have hn := hd a b
  unfold orderedSign signEntry
  split_ifs <;> first | rfl | omega

lemma threshold_det (m : ℕ) :
    (Matrix.of fun (a b : Fin (m+1)) => if b < a then (-1 : ℝ) else 1).det = (2:ℝ)^m := by
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun a b => if b < a then -1 else 1
  let B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
    fun a b => if b = 0 then A a 0 else if a = b then 2 else 0
  have hdet : A.det = B.det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1)
    · intro i; simp [B]
    · intro i j
      dsimp [A,B]
      simp only [Fin.succ_ne_zero, if_false, one_mul]
      split_ifs <;> simp_all only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff] <;>
        first | omega | norm_num
  change A.det = _
  rw [hdet, Matrix.det_of_lowerTriangular]
  · rw [Fin.prod_univ_succ]
    simp [B,A]
  · intro i j hij
    change i < j at hij
    have hj : j ≠ 0 := by intro h; subst j; exact (Fin.not_lt_zero i) hij
    have hi : i ≠ j := ne_of_lt hij
    simp [B,hj,hi]

lemma pattern_det (x y : Fin r → ℤ) (hy : StrictMono y) (hd : ∀ a b, x a ≠ y b)
    (he : Even r) (hr : 0 < r) (h : alternating x y) :
    (orderedSign x y).det = (2 : ℝ)^(r-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rcases h with h | h
  · have hm : orderedSign x y = Matrix.of (fun a b => if b < a then (-1:ℝ) else 1) := by
      ext a b; rw [sign_threshold x y hy hd, h]; rfl
    rw [hm, threshold_det]
    simp
  · have hm : orderedSign x y =
        -(Matrix.of (fun (a b : Fin (m+1)) => if b < a then (-1:ℝ) else 1)).transpose := by
      ext a b
      rw [sign_threshold x y hy hd, h]
      simp only [Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply]
      split_ifs <;> first | omega | norm_num
    rw [hm, Matrix.det_neg, Matrix.det_transpose, threshold_det]
    simp [he.neg_one_pow]

lemma nonzero_alternating (x y : Fin r → ℤ) (hx : StrictMono x) (hy : StrictMono y)
    (hd : ∀ a b, x a ≠ y b) (hr : 0 < r) (hne : (orderedSign x y).det ≠ 0) :
    alternating x y := by
  have hbound (a) : belowCount x y a ≤ r := by
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hmono : Monotone (belowCount x y) := by
    intro a b hab
    apply Finset.card_le_card
    intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.mp hc).2 (hx.monotone hab)⟩
  have hinj : Function.Injective (belowCount x y) := by
    intro a b hab
    by_contra hn
    apply hne
    apply Matrix.det_zero_of_row_eq hn
    funext c
    simp only [sign_threshold x y hy hd, hab]
  have hstrict := hmono.strictMono_of_injective hinj
  by_cases ht : ∃ b, belowCount x y b = r
  · obtain ⟨b,hb⟩ := ht
    have hpos (a) : 0 < belowCount x y a := by
      by_contra hh
      have ha : belowCount x y a = 0 := by omega
      have hab : a ≠ b := by intro h; subst b; omega
      have hz : (Matrix.updateRow (orderedSign x y) a
          ((orderedSign x y) a + (orderedSign x y) b)).det = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero a
        intro c
        simp [Matrix.updateRow_self, Pi.add_apply, sign_threshold x y hy hd, ha,hb,c.isLt]
      rw [Matrix.det_updateRow_add_self _ hab] at hz
      exact hne hz
    let f : Fin r → Fin r := fun a => ⟨belowCount x y a - 1, by have := hbound a; omega⟩
    have hf : StrictMono f := by
      intro a b hab
      have := hstrict hab
      have := hpos a
      change belowCount x y a - 1 < belowCount x y b - 1
      omega
    right
    intro a
    have hh := congrArg Fin.val (congrFun hf.eq_id a)
    dsimp [f] at hh
    have := hpos a
    omega
  · let f : Fin r → Fin r := fun a => ⟨belowCount x y a, by
      have := hbound a
      have : belowCount x y a ≠ r := fun h => ht ⟨a,h⟩
      omega⟩
    have hf : StrictMono f := hstrict
    left
    intro a
    exact congrArg Fin.val (congrFun hf.eq_id a)

theorem disjointEven (x y : Fin r → ℤ) (hx : StrictMono x) (hy : StrictMono y)
    (hd : ∀ a b, x a ≠ y b) (he : Even r) (hr : 0 < r) :
    (orderedSign x y).det = if alternating x y then (2 : ℝ)^(r-1) else 0 := by
  split_ifs with h
  · exact pattern_det x y hy hd he hr h
  · by_contra hn
    exact h (nonzero_alternating x y hx hy hd hr hn)
end CyclicPoint.Layer1
