/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SeparatorSections
noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma split_card_lower (X : Config n k) {S τ : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g) : k + 1 ≤ S.card := by
  classical
  obtain ⟨a, ha, hp⟩ := hw.2.2.2.1
  have hn : a ∉ τ := fun h => (ne_of_gt hp) (hw.2.2.1 a h)
  have h := Finset.card_le_card (Finset.insert_subset ha hw.1)
  simpa [Finset.card_insert_of_notMem hn, hw.2.1] using h

/-- Forms vanishing on the same `k` general-position labels are proportional. -/
lemma form_multiple_on (X : Config n k) (hgp : GeneralPosition X) {τ : Finset (Fin n)}
    (hcard : τ.card = k) (f g : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hf : ∀ a ∈ τ, f (X a) = 0) (hg : ∀ a ∈ τ, g (X a) = 0)
    {p : Fin n} (hp : g (X p) ≠ 0) : ∃ r : ℝ, f = r • g := by
  classical
  have hpτ : p ∉ τ := fun h => hp (hg p h)
  refine ⟨f (X p) / g (X p), ?_⟩
  apply AffineMap.ext_on (gp_span X hgp (insert p τ) (by simp [hpτ, hcard]))
  rintro _ ⟨a, ha, rfl⟩
  change f (X a) = f (X p) / g (X p) * g (X a)
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact (div_mul_cancel₀ _ hp).symm
  · rw [hf a ha, hg a ha, mul_zero]

lemma separating_section (X : Config n k) (hgp : GeneralPosition X) {S τ : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g) (hτ : SeparatingIn X S τ) :
    convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | g y = 0} =
      convexHull ℝ (X '' (τ : Set (Fin n))) := by
  obtain ⟨_, hc, _, f, hf, ⟨a, _, ha⟩, _, hsec⟩ := hτ
  obtain ⟨p, _, hp⟩ := hw.2.2.2.1
  obtain ⟨r, hr⟩ := form_multiple_on X hgp hc f g hf hw.2.2.1 hp.ne'
  have hr0 : r ≠ 0 := by
    intro hz
    subst r
    simp only [zero_smul] at hr
    rw [hr] at ha
    exact (lt_irrefl 0) ha
  have he : {y | f y = 0} = {y | g y = 0} := by
    ext y
    change f y = 0 ↔ g y = 0
    rw [hr]
    change r * g y = 0 ↔ _
    exact mul_eq_zero.trans (or_iff_right hr0)
  rwa [he] at hsec

lemma gp_zero_labels (X : Config n k) (hgp : GeneralPosition X) {τ : Finset (Fin n)}
    (hc : τ.card = k) (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hg : g ≠ 0)
    (hz : ∀ a ∈ τ, g (X a) = 0) :
    (Finset.univ.filter fun a => g (X a) = 0) = τ := by
  classical
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz a ha⟩
  · rw [hc]
    exact gp_zero_card X hgp g hg

set_option maxHeartbeats 1000000 in
/-- Coordinate form on a facet, obtained by adjoining any further label. -/
lemma gp_facet_coord (X : Config n k) (hgp : GeneralPosition X) {F : Finset (Fin n)}
    (hc : F.card = k) {p a : Fin n} (hp : p ∉ F) (ha : a ∈ F) :
    ∃ f : (Fin k → ℝ) →ᵃ[ℝ] ℝ, f (X a) = 1 ∧ ∀ b ∈ F, b ≠ a → f (X b) = 0 := by
  classical
  let T := insert p F
  have ht : T.card = k + 1 := by simp [T, hp, hc]
  let B : AffineBasis T ℝ (Fin k → ℝ) :=
    ⟨fun i => X i, hgp T (by omega), by
      rw [show Set.range (fun i : T => X i) = X '' (T : Set (Fin n)) by ext y; simp]
      exact gp_span X hgp T (by omega)⟩
  let i : T := ⟨a, Finset.mem_insert_of_mem ha⟩
  refine ⟨B.coord i, ?_, ?_⟩
  · change B.coord i (B i) = 1
    exact B.coord_apply_eq i
  intro b hb hba
  let j : T := ⟨b, Finset.mem_insert_of_mem hb⟩
  change B.coord i (B j) = 0
  exact B.coord_apply_ne (show i ≠ j from fun h => hba (congrArg Subtype.val h).symm)

/-- Relative interior of an independent facet avoids the hull of any proper subset. -/
lemma facet_relint_subset_labels (X : Config n k) (hgp : GeneralPosition X)
    {F T : Finset (Fin n)} (hc : F.card = k) {p : Fin n} (hp : p ∉ F)
    (hTF : T ⊆ F) {y : Fin k → ℝ}
    (hy : y ∈ intrinsicInterior ℝ (convexHull ℝ (X '' (F : Set (Fin n)))))
    (hyT : y ∈ convexHull ℝ (X '' (T : Set (Fin n)))) : F ⊆ T := by
  classical
  intro a ha
  by_contra haT
  obtain ⟨f, hfa, hf⟩ := gp_facet_coord X hgp hc hp ha
  have hnon : ∀ z ∈ convexHull ℝ (X '' (F : Set (Fin n))), 0 ≤ f z := by
    apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage f)
    rintro _ ⟨b, hb, rfl⟩
    by_cases hba : b = a
    · simpa [hba, hfa]
    · simp [hf b hb hba]
  have hpos := affine_pos_on_intrinsicInterior f hnon
    (subset_convexHull ℝ _ ⟨a, ha, rfl⟩) (by rw [hfa]; norm_num) hy
  have hz := hull_form_zero X T f (fun b hb => hf b (hTF hb) (fun h => haT (h ▸ hb))) y hyT
  linarith
end Laminar
