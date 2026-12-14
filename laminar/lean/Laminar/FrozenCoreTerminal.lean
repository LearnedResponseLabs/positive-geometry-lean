/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenEdgeSections
import Mathlib.Analysis.LocallyConvex.Separation
noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

lemma frozen_section_of_no_edge_crossing (X : Config n k) (hk : 1 ≤ k)
    (hgp : GeneralPosition X) {C τ : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X C ∅ τ g)
    (hedge : ∀ a b, CoreEdge X C a b → ¬ (0 < g (X a) ∧ g (X b) < 0)) :
    convexHull ℝ (X '' (C : Set (Fin n))) ∩ {y | g y = 0} =
      convexHull ℝ (X '' (τ : Set (Fin n))) := by
  apply Set.Subset.antisymm
  · intro y hy
    by_contra hout
    obtain ⟨f, u, hfy, hfu⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _) (((Set.toFinite (X '' (τ : Set (Fin n)))).isCompact_convexHull ℝ).isClosed) hout
    let h : (Fin k → ℝ) →ᵃ[ℝ] ℝ := f.toLinearMap.toAffineMap - AffineMap.const ℝ _ u
    have hτ : ∀ a ∈ τ, 0 ≤ h (X a) := by
      intro a ha
      change 0 ≤ f (X a) - u
      have hh := hfu (X a) (subset_convexHull ℝ _ (Set.mem_image_of_mem X ha))
      linarith
    have hhy : h y < 0 := by change f y - u < 0; linarith
    obtain ⟨a, b, hab, hga, hgb⟩ := frozen_section_edge X hk hgp hw h hτ hy.1 hy.2 hhy
    exact hedge a b hab ⟨hga, hgb⟩
  · intro y hy
    refine ⟨convexHull_mono (Set.image_mono (show (τ : Set (Fin n)) ⊆ C from hw.1)) hy, ?_⟩
    have hp := frozen_hull_nonneg X τ g (fun a ha => le_of_eq (hw.2.2.1 a ha).symm) y hy
    have hn := frozen_hull_nonneg X τ (-g) (fun a ha => by
      change 0 ≤ -g (X a); rw [hw.2.2.1 a ha]; simp) y hy
    change g y = 0
    change 0 ≤ -g y at hn
    linarith

lemma frozen_core_terminal (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    (hsep : ∀ τ, ¬ SeparatingIn X C τ)
    (hedge : ∀ a b, CoreEdge X C a b → ∃ F ∈ inh, a ∈ F ∧ b ∈ F) :
    Terminal X C inh := by
  intro τ ⟨g, hw⟩
  apply hsep τ
  apply (separatingIn_iff_section X hk hgp (splitWitness_empty X hw)).mpr
  apply frozen_section_of_no_edge_crossing X (by omega) hgp (splitWitness_empty X hw)
  intro a b hab hsign
  obtain ⟨F, hF, ha, hb⟩ := hedge a b hab
  rcases frozen_avoids_pair X hw hsign.1 hsign.2 F hF with h | h
  · exact h ha
  · exact h hb

end Laminar
