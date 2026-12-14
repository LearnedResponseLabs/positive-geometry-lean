/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FillFixtures
import Laminar.FillSplits
import Laminar.SeparatorFixtureProofs
import Laminar.CellFixtureProofs

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma terminal_of_card_le (X : Config n k) {C : Finset (Fin n)} (inh : Finset (Finset (Fin n)))
    (hc : C.card ≤ k + 1) : Terminal X C inh := by
  classical
  rintro τ ⟨g, hw⟩
  obtain ⟨p, hp, hpg⟩ := hw.2.2.2.1
  obtain ⟨q, hq, hqg⟩ := hw.2.2.2.2.1
  have hpτ : p ∉ τ := fun h => hpg.ne' (hw.2.2.1 p h)
  have hqτ : q ∉ τ := fun h => hqg.ne (hw.2.2.1 q h)
  have hpq : p ≠ q := by rintro rfl; linarith
  have hs : insert p (insert q τ) ⊆ C := Finset.insert_subset hp (Finset.insert_subset hq hw.1)
  have hh := Finset.card_le_card hs
  have hpnot : p ∉ insert q τ := by simp [hpq, hpτ]
  rw [Finset.card_insert_of_notMem hpnot, Finset.card_insert_of_notMem hqτ, hw.2.1] at hh
  omega

lemma splitWitness_reached (X : Config n k) (hgp : GeneralPosition X) {C τ : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hr : Reached X C inh) (hw : SplitWitness X C ∅ τ g) (hs : SeparatingIn X C τ) :
    SplitWitness X C inh τ g :=
  ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
    fun F hF => separating_avoids_supporting X hgp hw hs (reached_inherited_supporting X hr F hF)⟩

end Laminar
namespace Laminar.FillFixtures
open Laminar Laminar.SeparatorFixtures Laminar.CellFixtures
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

lemma stack6_split012 : SplitWitness stack6 Finset.univ ∅ {0,1,2} (axis 2) := by
  refine ⟨Finset.subset_univ _, by decide, ?_, ⟨3, by simp, by norm_num [axis, stack6]⟩,
    ⟨4, by simp, by norm_num [axis, stack6]⟩, ?_⟩
  · intro i hi; fin_cases i <;> norm_num [axis, stack6, Fin.ext_iff] at *
  · intro F hF; exact False.elim (Finset.notMem_empty _ hF)

lemma stack6_children012 : childPts stack6 Finset.univ {0,1,2} (axis 2) = {0,1,2,3,5} ∧
    childPts stack6 Finset.univ {0,1,2} (-axis 2) = {0,1,2,4} := by
  constructor <;> ext i <;> fin_cases i <;> norm_num [childPts, axis, stack6, Fin.ext_iff]

lemma stack6_split013 : SplitWitness stack6 {0,1,2,3,5} ∅ {0,1,3} (axis 1) := by
  refine ⟨by decide, by decide, ?_, ⟨2, by simp, by norm_num [axis, stack6]⟩,
    ⟨5, by simp, by norm_num [axis, stack6]⟩, ?_⟩
  · intro i hi; fin_cases i <;> norm_num [axis, stack6, Fin.ext_iff] at *
  · intro F hF; exact False.elim (Finset.notMem_empty _ hF)

lemma stack6_children013 : childPts stack6 {0,1,2,3,5} {0,1,3} (axis 1) = {0,1,2,3} ∧
    childPts stack6 {0,1,2,3,5} {0,1,3} (-axis 1) = {0,1,3,5} := by
  constructor <;> ext i <;> fin_cases i <;>
    simp only [childPts, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff] <;> norm_num [axis, stack6]

theorem stack6_fill : Tiling stack6 Finset.univ ∅ stack6Tiles stack6Splits ∧ Fills stack6 Finset.univ stack6Tiles := by
  let inh := childInh stack6 Finset.univ ∅ {0,1,2} (axis 2)
  have hr : Reached stack6 {0,1,2,3,5} inh := by
    simpa only [stack6_children012.1] using (Reached.split Reached.root stack6_split012)
  have hs : SeparatingIn stack6 {0,1,2,3,5} {0,1,3} := by
    rw [← stack6_children012.1]
    exact (child_separating_iff stack6 stack6_gp stack6_split012 stack6_separating.1 (by decide)).mpr
      ⟨stack6_separating.2, by rw [stack6_children012.1]; decide⟩
  have hw := splitWitness_reached stack6 stack6_gp hr stack6_split013 hs
  have hT : Tiling stack6 {0,1,2,3,5} inh {{0,1,2,3}, {0,1,3,5}} {{0,1,3}} := by
    have h := Tiling.split hw
      (Tiling.leaf (terminal_of_card_le stack6 _ (by rw [stack6_children013.1]; decide)))
      (Tiling.leaf (terminal_of_card_le stack6 _ (by rw [stack6_children013.2]; decide)))
    simpa [stack6_children013.1, stack6_children013.2, Finset.singleton_union] using h
  have hf : Fills stack6 {0,1,2,3,5} {{0,1,2,3}, {0,1,3,5}} := by
    have hc := (section_iff_cover stack6 stack6_split013).mp (separating_section stack6 stack6_gp stack6_split013 hs)
    rw [stack6_children013.1, stack6_children013.2] at hc
    simpa only [Finset.singleton_union] using fills_union stack6
      (fills_leaf stack6 {0,1,2,3}) (fills_leaf stack6 {0,1,3,5}) hc
  constructor
  · have h := Tiling.split stack6_split012
      (by simpa only [stack6_children012.1] using hT)
      (Tiling.leaf (terminal_of_card_le stack6 _ (by rw [stack6_children012.2]; decide)))
    convert h using 1 <;> simp [stack6Tiles, stack6Splits, stack6_children012.2,
      Finset.union_comm, Finset.insert_comm]
  · have hc := (section_iff_cover stack6 stack6_split012).mp stack6_section012
    rw [stack6_children012.1, stack6_children012.2] at hc
    convert fills_union stack6 hf (fills_leaf stack6 {0,1,2,4}) hc using 1
    decide

def tetraSplitForm : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := axis 2 - axis 1

lemma tetraPlus_split014 : SplitWitness tetraPlus Finset.univ ∅ {0,1,4} tetraSplitForm := by
  refine ⟨Finset.subset_univ _, by decide, ?_, ⟨3, by simp, by norm_num [tetraSplitForm, axis, tetraPlus]⟩,
    ⟨2, by simp, by norm_num [tetraSplitForm, axis, tetraPlus]⟩, ?_⟩
  · intro i hi; fin_cases i <;> norm_num [tetraSplitForm, axis, tetraPlus, Fin.ext_iff] at *
  · intro F hF; exact False.elim (Finset.notMem_empty _ hF)

lemma tetraPlus_inner : tetraPlus 4 ∈ convexHull ℝ
    (tetraPlus '' (↑((Finset.univ : Finset (Fin 5)).erase 4) : Set (Fin 5))) := by
  apply mem_convexHull_of_exists_fintype ![(2/5 : ℝ), 1/5, 1/5, 1/5]
    ![tetraPlus 0, tetraPlus 1, tetraPlus 2, tetraPlus 3]
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]
  · intro i; fin_cases i
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
  · ext j; fin_cases j <;> norm_num [Fin.sum_univ_succ, tetraPlus]

lemma tetraPlus_no_separator (τ : Finset (Fin 5)) : ¬ SeparatingIn tetraPlus Finset.univ τ := by
  intro hs
  have h4 : (4 : Fin 5) ∉ τ := fun h => hs.2.2.1 4 h tetraPlus_inner
  have hc := hs.2.1
  have cases : τ = {0,1,2} ∨ τ = {0,1,3} ∨ τ = {0,2,3} ∨ τ = {1,2,3} := by
    exact (by decide +kernel : ∀ t : Finset (Fin 5), t.card = 3 → 4 ∉ t →
      t = {0,1,2} ∨ t = {0,1,3} ∨ t = {0,2,3} ∨ t = {1,2,3}) τ hc h4
  apply supporting_not_separating tetraPlus tetraPlus_gp _ hs
  rcases cases with rfl | rfl | rfl | rfl
  · refine ⟨Finset.subset_univ _, by decide, axis 2, ?_, ?_⟩
    all_goals intro i hi; fin_cases i <;> norm_num [axis, tetraPlus, Fin.ext_iff] at *
  · refine ⟨Finset.subset_univ _, by decide, axis 1, ?_, ?_⟩
    all_goals intro i hi; fin_cases i <;> norm_num [axis, tetraPlus, Fin.ext_iff] at *
  · refine ⟨Finset.subset_univ _, by decide, axis 0, ?_, ?_⟩
    all_goals intro i hi; fin_cases i <;> norm_num [axis, tetraPlus, Fin.ext_iff] at *
  · refine ⟨Finset.subset_univ _, by decide, AffineMap.const ℝ _ 1 - axis 0 - axis 1 - axis 2, ?_, ?_⟩
    all_goals intro i hi; fin_cases i <;> norm_num [axis, tetraPlus, Fin.ext_iff] at *

theorem tetraPlus_no_fill :
    ¬ ∃ T Sp : Finset (Finset (Fin 5)), Tiling tetraPlus Finset.univ ∅ T Sp ∧ Fills tetraPlus Finset.univ T := by
  rintro ⟨T, Sp, ht, hf⟩
  have he : Sp = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro τ hτ
    exact tetraPlus_no_separator τ (fill_split_separating tetraPlus (by decide) tetraPlus_gp ht hf τ hτ)
  cases ht with
  | leaf h => exact h {0,1,4} ⟨tetraSplitForm, tetraPlus_split014⟩
  | split hw h₁ h₂ => simp at he

end Laminar.FillFixtures
