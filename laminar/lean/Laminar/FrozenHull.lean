/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenLocal
import Laminar.FrozenRelabel
noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma frozen_hull_eq (X : Config n k) {S V : Finset (Fin n)} (hVS : V ⊆ S)
    (hin : ∀ a ∈ S, X a ∈ convexHull ℝ (X '' (V : Set (Fin n)))) :
    convexHull ℝ (X '' (S : Set (Fin n))) = convexHull ℝ (X '' (V : Set (Fin n))) := by
  apply Set.Subset.antisymm
  · apply convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨a, ha, rfl⟩
    exact hin a ha
  · exact labels_hull_mono X hVS

lemma frozen_hull_positive (X : Config n k) {S V : Finset (Fin n)}
    (hin : ∀ a ∈ S, X a ∈ convexHull ℝ (X '' (V : Set (Fin n))))
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hp : ∃ a ∈ S, 0 < g (X a)) : ∃ a ∈ V, 0 < g (X a) := by
  by_contra! hn
  obtain ⟨a, ha, hga⟩ := hp
  have hh := frozen_hull_nonneg X V (-g) (by intro b hb; simpa using hn b hb) _ (hin a ha)
  change 0 ≤ -g (X a) at hh
  linarith

lemma frozen_separator_subset (X : Config n k) {S V τ : Finset (Fin n)} (hVS : V ⊆ S)
    (hin : ∀ a ∈ S, X a ∈ convexHull ℝ (X '' (V : Set (Fin n))))
    (hs : SeparatingIn X S τ) : τ ⊆ V := by
  intro a ha
  by_contra hn
  apply hs.2.2.1 a ha
  apply labels_hull_mono X (show V ⊆ S.erase a from ?_) (hin a (hs.1 ha))
  intro b hb
  exact Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hb), hVS hb⟩

lemma frozen_separator_hull_iff (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X)
    {S V : Finset (Fin n)} (hVS : V ⊆ S)
    (hin : ∀ a ∈ S, X a ∈ convexHull ℝ (X '' (V : Set (Fin n)))) (τ : Finset (Fin n)) :
    SeparatingIn X S τ ↔ SeparatingIn X V τ := by
  have hH := frozen_hull_eq X hVS hin
  constructor
  · intro hs
    obtain ⟨g, hw, hsec⟩ := separating_witness X hs
    have hτ := frozen_separator_subset X hVS hin hs
    have hp := frozen_hull_positive X hin g hw.2.2.2.1
    have hn : ∃ b ∈ V, g (X b) < 0 := by
      have hh := frozen_hull_positive X hin (-g) (splitWitness_neg X hw).2.2.2.1
      simpa using hh
    have hw' : SplitWitness X V ∅ τ g := ⟨hτ, hw.2.1, hw.2.2.1, hp, hn, hw.2.2.2.2.2⟩
    exact (separatingIn_iff_section X hk hgp hw').mpr (by simpa only [hH] using hsec)
  · intro hs
    obtain ⟨g, hw, hsec⟩ := separating_witness X hs
    have hw' : SplitWitness X S ∅ τ g := ⟨hw.1.trans hVS, hw.2.1, hw.2.2.1,
      hw.2.2.2.1.imp (fun _ h => ⟨hVS h.1, h.2⟩),
      hw.2.2.2.2.1.imp (fun _ h => ⟨hVS h.1, h.2⟩), hw.2.2.2.2.2⟩
    exact (separatingIn_iff_section X hk hgp hw').mpr (by simpa only [hH] using hsec)

lemma frozen_stacked_hull (X : Config n k) {V : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))) :
    ∀ a ∈ (Finset.univ : Finset (Fin n)), X a ∈ convexHull ℝ (X '' (V : Set (Fin n))) := by
  intro a _
  by_cases ha : a ∈ V
  · exact subset_convexHull ℝ _ ⟨a, ha, rfl⟩
  · obtain ⟨T, hT, hTa⟩ := hV a ha
    exact labels_hull_mono X (stacking_tile_subset X hK T hT) (interior_subset hTa)

theorem stacked_interior_separators (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))) (τ : Finset (Fin n)) :
    SeparatingIn X Finset.univ τ ↔ τ.card = k ∧ ∃ s₁ ∈ K, ∃ s₂ ∈ K, s₁ ≠ s₂ ∧ τ ⊆ s₁ ∧ τ ⊆ s₂ := by
  rw [frozen_separator_hull_iff X (by omega) hgp (Finset.subset_univ _) (frozen_stacked_hull X hK hV)]
  exact frozen_stacking_separators X hk hgp hK τ

end Laminar
