/- SPDX-License-Identifier: Apache-2.0
Even nonnegativity and the star-first odd nonnegativity specialization. -/
import CyclicPoint.Layer1.Disjoint
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer1
variable {n r k : ℕ}
lemma orderedEvenNonnegative (x y : Fin r → ℤ) (hx : StrictMono x) (hy : StrictMono y)
    (he : Even r) : 0 ≤ (orderedSign x y).det := by
  by_cases hz : r = 0
  · subst r; rw [emptyMinor]; norm_num
  have hr : 0 < r := Nat.pos_of_ne_zero hz
  rw [tieIdentity x y hx hy]
  unfold tieAverage
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro e _
  obtain ⟨hxx,hyy,hd,_⟩ := perturbOrder x y hx hy e
  rw [disjointEven _ _ hxx hyy hd he hr]
  split_ifs <;> positivity

lemma labelStrict (I : Bases n r) : StrictMono (fun a => (TP.index I a).val : Fin r → ℤ) := by
  intro a b hab
  have h := (I.1.orderEmbOfFin I.2).strictMono hab
  change (TP.index I a).val < (TP.index I b).val at h
  change (↑(TP.index I a).val : ℤ) < ↑(TP.index I b).val
  exact_mod_cast h

lemma signCoordinate (I J : Bases n r) :
    (signMatrix n).submatrix (TP.index I) (TP.index J) =
      orderedSign (fun a => (TP.index I a).val) (fun b => (TP.index J b).val) := by
  ext a b
  simp only [Matrix.submatrix_apply, signMatrix, orderedSign, signEntry, Fin.lt_def]
  split_ifs <;> first | rfl | omega

theorem evenNonnegative (he : Even r) (I J : Bases n r) :
    0 ≤ compound (signMatrix n) I J := by
  unfold compound
  rw [signCoordinate]
  exact orderedEvenNonnegative _ _ (labelStrict I) (labelStrict J) he

lemma augmentedLabelStrict (I : Bases n r) :
    StrictMono (Fin.cons 0 (fun a => (TP.index I a).val + 1) : Fin (r+1) → ℤ) := by
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · intro h; exact False.elim ((lt_irrefl _) h)
  · intro _; simp only [Fin.cons_zero, Fin.cons_succ]; omega
  · intro h; exact False.elim ((Fin.not_lt_zero _) h)
  · intro h
    simp only [Fin.cons_succ]
    have hh := labelStrict I (Fin.succ_lt_succ_iff.mp h)
    dsimp at hh
    omega

lemma augmentedSign (I J : Bases n r) :
    starBorder ((signMatrix n).submatrix (TP.index I) (TP.index J))
      (fun _ => 1) (fun _ => 1) =
    orderedSign (Fin.cons 0 (fun a => (TP.index I a).val + 1))
      (Fin.cons 0 (fun b => (TP.index J b).val + 1)) := by
  ext a b
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  all_goals
    simp only [starBorder, orderedSign, signEntry, Fin.cons_zero, Fin.cons_succ,
      signMatrix, Matrix.submatrix_apply, Fin.lt_def,
      Int.add_lt_add_iff_right]
    split_ifs <;> first | rfl | omega

theorem oddNonnegative (hk : Even k) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (I J : Bases n (k+1)) : 0 ≤ contracted (weightedSign s) s I J := by
  change 0 ≤ contracted (weightedSign s) (distinguished s) I J
  rw [oddFactorization, augmentedSign]
  apply mul_nonneg
  · exact le_of_lt (mul_pos (scalePositive s hs I) (scalePositive s hs J))
  · exact orderedEvenNonnegative _ _ (augmentedLabelStrict I) (augmentedLabelStrict J)
      (by simpa [Nat.add_assoc] using hk.add (show Even 2 from ⟨1,rfl⟩))
end CyclicPoint.Layer1
