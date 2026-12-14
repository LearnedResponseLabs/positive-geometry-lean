/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistReferenceSigns
import Laminar.CoexistLiftCompact

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}
set_option maxHeartbeats 1000000

def coexistBary (F : Finset (Fin n)) (X : Config n 3) : Fin 3 → ℝ :=
  (1/3 : ℝ) • ∑ r ∈ F, X r

lemma coexistBary_form (F : Finset (Fin n)) (hF : F.card = 3) (X : Config n 3)
    (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) : g (coexistBary F X) = (1/3 : ℝ) * ∑ r ∈ F, g (X r) := by
  have hw : ∑ r ∈ F, (1/3 : ℝ) = 1 := by simp [hF]
  have hm := Finset.map_affineCombination F X (fun _ => (1/3 : ℝ)) hw g
  rw [F.affineCombination_eq_linear_combination _ _ hw,
    F.affineCombination_eq_linear_combination _ _ hw] at hm
  simpa [coexistBary, Finset.smul_sum, Finset.mul_sum, smul_eq_mul] using hm

lemma coexistBary_continuous (F : Finset (Fin n)) : Continuous (coexistBary F) := by
  unfold coexistBary
  exact (continuous_finsetSum F (fun i _ => continuous_apply i)).const_smul (1/3 : ℝ)

lemma coexistBary_orient (F : Finset (Fin n)) (hF : F.card = 3) (Z : Config n 3)
    (q : Fin 4 → Fin n) (hq : Function.Injective q) (j : Fin 4) :
    orient (Function.update Z (q j) (coexistBary F Z)) q =
      (1/3 : ℝ) * ∑ r ∈ F, orient Z (Function.update q j r) := by
  rw [coexist_orient_update_config Z q hq j, coexistBary_form F hF]
  simp_rw [coexist_row_label]

lemma coexist_tile_replace {S F U : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p w : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    (hU : U ∈ K) (hFU : F ⊆ U) (hw : w ∈ U) (hwF : w ∉ F)
    (X : Config n 3) (hX : GeneralPosition X)
    (hs : Stacking X (insert p S) (insert (insert p F) K))
    (q : Fin 4 → Fin n) (hq : Function.Injective q) (j : Fin 4) (hj : q j = p)
    (hQ : coexistQuadLabels q = insert p F) :
    CoexistRequired S K (Function.update q j w) ∧
      SignType.sign (orient X (Function.update q j w)) = -SignType.sign (orient X q) := by
  have hwS := h.tile_subset U hU hw
  have hpF : p ∉ F := fun hh => hp (h.tile_subset U hU (hFU hh))
  have hUp : insert w F = U := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hw hFU)
    rw [Finset.card_insert_of_notMem hwF, hF, h.tile_card U hU]
  have he : coexistQuadLabels (Function.update q j w) = U := by
    rw [coexist_labels_update q hq j w, hj, hQ, Finset.erase_insert hpF, hUp]
  have hi : Function.Injective (Function.update q j w) := by
    apply coexist_update_injective q hq j w
    simpa [hj, hQ, Finset.erase_insert hpF] using hwF
  refine ⟨⟨hi, by rw [he]; exact h.tile_subset U hU, Or.inl (by rwa [he])⟩, ?_⟩
  have hb := coexist_beyond_of_stack h hp hF hu X hX hs
  obtain ⟨f, hf0, hfp⟩ := hb.1.2.2
  rw [← coexist_row_label]
  apply coexist_row_opposite_sign X hX q hq j f
  · intro i hij
    apply hf0
    have hm : q i ∈ coexistQuadLabels q := mem_coexistQuadLabels.mpr ⟨i, rfl⟩
    rw [hQ] at hm
    exact (Finset.mem_insert.mp hm).resolve_left (fun hh => hij (hq (hh.trans hj.symm)))
  · rw [hj]; exact hb.2.1 f hf0 hfp
  · exact hfp w hwS hwF

lemma coexistBary_tile_zero {F : Finset (Fin n)} (hF : F.card = 3)
    (Z : Config n 3) (q : Fin 4 → Fin n) (hq : Function.Injective q) (j : Fin 4)
    (hpF : q j ∉ F) (hQ : coexistQuadLabels q = insert (q j) F) :
    orient (Function.update Z (q j) (coexistBary F Z)) q = 0 := by
  rw [coexistBary_orient F hF Z q hq j]
  have hz : ∀ r ∈ F, orient Z (Function.update q j r) = 0 := by
    intro r hr
    apply coexist_orient_noninjective
    intro hh
    apply coexist_update_injective_not_mem q j r hh
    rw [hQ, Finset.erase_insert hpF]
    exact hr
  simp [Finset.sum_eq_zero hz]

end Laminar
