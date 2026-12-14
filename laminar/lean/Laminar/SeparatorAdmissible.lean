/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SeparatorAffine
noncomputable section
namespace Laminar
variable {n k : ℕ}

theorem separating_avoids_supporting (X : Config n k) (hgp : GeneralPosition X) {S τ F : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g) (hτ : SeparatingIn X S τ) (hF : SupportingIn X S F) :
    ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ (X '' (F : Set (Fin n)))), g y ≠ 0 := by
  classical
  obtain ⟨hFS, hcF, f, hf, hfp⟩ := hF
  have hex : ∃ p ∈ S, p ∉ F := by
    by_contra! hn
    have := Finset.card_le_card hn
    have := split_card_lower X hw
    omega
  obtain ⟨p, hpS, hpF⟩ := hex
  intro y hy hgy
  have hyS := labels_hull_mono X hFS (intrinsicInterior_subset hy)
  have hyτ : y ∈ convexHull ℝ (X '' (τ : Set (Fin n))) :=
    separating_section X hgp hw hτ ▸ ⟨hyS, hgy⟩
  have hfy : f y = 0 := hull_form_zero X F f hf y (intrinsicInterior_subset hy)
  have hn : ∀ a ∈ S, 0 ≤ f (X a) := by
    intro a ha
    by_cases haF : a ∈ F
    · exact (hf a haF).ge
    · exact (hfp a ha haF).le
  have hycut := hull_zero_cut X τ f (fun a ha => hn a (hw.1 ha)) hyτ hfy
  have hsubF : (τ.filter fun a => f (X a) = 0) ⊆ F := by
    intro a ha
    obtain ⟨ha, haz⟩ := Finset.mem_filter.mp ha
    by_contra haF
    exact (ne_of_gt (hfp a (hw.1 ha) haF)) haz
  have hFτ : F ⊆ τ := (facet_relint_subset_labels X hgp hcF hpF hsubF hy hycut).trans
    (Finset.filter_subset _ _)
  have he : F = τ := Finset.eq_of_subset_of_card_le hFτ (by rw [hcF, hw.2.1])
  subst F
  obtain ⟨a, ha, hga⟩ := hw.2.2.2.1
  obtain ⟨b, hb, hgb⟩ := hw.2.2.2.2.1
  have haτ : a ∉ τ := fun h => hga.ne' (hw.2.2.1 a h)
  have hbτ : b ∉ τ := fun h => hgb.ne (hw.2.2.1 b h)
  obtain ⟨r, hr⟩ := form_multiple_on X hgp hw.2.1 f g hf hw.2.2.1 hga.ne'
  have hfa := hfp a ha haτ
  have hfb := hfp b hb hbτ
  rw [hr] at hfa hfb
  change 0 < r * g (X a) at hfa
  change 0 < r * g (X b) at hfb
  have hrp : 0 < r := (mul_pos_iff.mp hfa).resolve_right (by rintro ⟨_, h⟩; linarith) |>.1
  have := mul_neg_of_pos_of_neg hrp hgb
  linarith

theorem reached_separating_admissible (X : Config n k) (hgp : GeneralPosition X) {C τ : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} (hr : Reached X C inh) (hτ : SeparatingIn X C τ) :
    AdmissibleSplit X C inh τ := by
  have hs := hτ.1
  have hc := hτ.2.1
  obtain ⟨g, hz, hp, hn, _⟩ := hτ.2.2.2
  have hw : SplitWitness X C ∅ τ g := ⟨hs, hc, hz, hp, hn, by intro F hF; exact False.elim (Finset.notMem_empty _ hF)⟩
  exact ⟨g, hs, hc, hz, hp, hn, fun F hF =>
    separating_avoids_supporting X hgp hw hτ (reached_inherited_supporting X hr F hF)⟩
end Laminar
