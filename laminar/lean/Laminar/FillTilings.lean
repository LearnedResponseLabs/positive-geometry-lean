/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FillDefs
import Laminar.BisectionSplits
import Laminar.SeparatorSections

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma childPts_ssubset (X : Config n k) {C τ : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g) : childPts X C τ g ⊂ C := by
  classical
  refine Finset.ssubset_iff_subset_ne.mpr ⟨childPts_subset X hw, ?_⟩
  intro he
  obtain ⟨b, hb, hn⟩ := hw.2.2.2.2.1
  have hh : b ∈ childPts X C τ g := he.symm ▸ hb
  rcases Finset.mem_union.mp hh with hh | hh
  · exact (not_lt_of_ge (Finset.mem_filter.mp hh).2.le) hn
  · exact hn.ne (hw.2.2.1 b hh)

theorem tiling_exists (X : Config n k) (C : Finset (Fin n)) (inh : Finset (Finset (Fin n))) :
    ∃ T Sp : Finset (Finset (Fin n)), Tiling X C inh T Sp := by
  classical
  induction C using Finset.strongInductionOn generalizing inh with
  | _ C ih =>
    by_cases h : Terminal X C inh
    · exact ⟨{C}, ∅, Tiling.leaf h⟩
    · simp only [Terminal, not_forall, not_not] at h
      obtain ⟨τ, g, hw⟩ := h
      obtain ⟨T₁, Sp₁, h₁⟩ := ih _ (childPts_ssubset X hw) (childInh X C inh τ g)
      obtain ⟨T₂, Sp₂, h₂⟩ := ih _ (childPts_ssubset X (splitWitness_neg X hw))
        (childInh X C inh τ (-g))
      exact ⟨T₁ ∪ T₂, insert τ (Sp₁ ∪ Sp₂), Tiling.split hw h₁ h₂⟩

theorem tiling_tile_reached (X : Config n k) {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (hr : Reached X C inh) (ht : Tiling X C inh T Sp) :
    ∀ t ∈ T, ∃ inh' : Finset (Finset (Fin n)), Reached X t inh' ∧ Terminal X t inh' := by
  revert hr
  induction ht with
  | leaf h =>
    intro hr t ht
    obtain rfl := Finset.mem_singleton.mp ht
    exact ⟨_, hr, h⟩
  | split hw h₁ h₂ ih₁ ih₂ =>
    intro hr t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact ih₁ (Reached.split hr hw) t ht
    · exact ih₂ (Reached.split hr (splitWitness_neg X hw)) t ht

lemma tiling_tile_subset (X : Config n k) {C : Finset (Fin n)}
    {inh T Sp : Finset (Finset (Fin n))} (ht : Tiling X C inh T Sp) :
    ∀ t ∈ T, t ⊆ C := by
  induction ht with
  | leaf h => simp
  | split hw h₁ h₂ ih₁ ih₂ =>
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact (ih₁ t ht).trans (childPts_subset X hw)
    · exact (ih₂ t ht).trans (childPts_subset X (splitWitness_neg X hw))

theorem tiling_laminar (X : Config n k) {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X C inh T Sp) :
    ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      Disjoint (interior (convexHull ℝ (X '' (t₁ : Set (Fin n)))))
        (interior (convexHull ℝ (X '' (t₂ : Set (Fin n))))) := by
  induction ht with
  | leaf h => simp
  | split hw h₁ h₂ ih₁ ih₂ =>
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;>
      rcases Finset.mem_union.mp hb with hb | hb
    · exact ih₁ a ha b hb hab
    · exact (children_interiors_disjoint X hw).mono
        (interior_mono (labels_hull_mono X (tiling_tile_subset X h₁ a ha)))
        (interior_mono (labels_hull_mono X (tiling_tile_subset X h₂ b hb)))
    · exact (children_interiors_disjoint X hw).symm.mono
        (interior_mono (labels_hull_mono X (tiling_tile_subset X h₂ a ha)))
        (interior_mono (labels_hull_mono X (tiling_tile_subset X h₁ b hb)))
    · exact ih₂ a ha b hb hab

end Laminar
