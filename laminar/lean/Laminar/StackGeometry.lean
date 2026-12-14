/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackBasic
import Laminar.SeparatorBoundary

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 500000

lemma supporting_extra_label (X : Config n k) {S F : Finset (Fin n)}
    (hc : k + 1 ≤ S.card) (hF : SupportingIn X S F) : ∃ q ∈ S, q ∉ F := by
  by_contra! hn
  have := Finset.card_le_card hn
  have := hF.2.1
  omega

/-- Rotate the supporting form about a ridge until another old label is met. -/
lemma beyond_neighbor_form (X : Config n k) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} {p a : Fin n} (hc : k + 1 ≤ S.card)
    (hb : BeyondOnly X S F p) (ha : a ∈ F)
    (g f : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hg : ∀ b ∈ F, g (X b) = 0) (hgpS : ∀ b ∈ S, b ∉ F → 0 < g (X b))
    (hfa : f (X a) = 1) (hf : ∀ b ∈ F, b ≠ a → f (X b) = 0) :
    ∃ r : ℝ, (∀ b ∈ S, 0 ≤ (f - r • g) (X b)) ∧ 0 < (f - r • g) (X p) := by
  classical
  obtain ⟨q₀, hq₀S, hq₀F⟩ := supporting_extra_label X hc hb.1
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image (S \ F)
    (fun b => f (X b) / g (X b)) ⟨q₀, Finset.mem_sdiff.mpr ⟨hq₀S, hq₀F⟩⟩
  obtain ⟨hqS, hqF⟩ := Finset.mem_sdiff.mp hq
  let r := f (X q) / g (X q)
  let h := f - r • g
  have hqg := hgpS q hqS hqF
  have hqz : h (X q) = 0 := by
    change f (X q) - (f (X q) / g (X q)) * g (X q) = 0
    rw [div_mul_cancel₀ _ hqg.ne', sub_self]
  have haz : h (X a) = 1 := by change f (X a) - r * g (X a) = 1; rw [hfa, hg a ha]; ring
  have hzero : ∀ b ∈ F, b ≠ a → h (X b) = 0 := by
    intro b hb hba
    change f (X b) - r * g (X b) = 0
    rw [hf b hb hba, hg b hb]; ring
  have hnon : ∀ b ∈ S, 0 ≤ h (X b) := by
    intro b hbS
    by_cases hbF : b ∈ F
    · by_cases hba : b = a
      · simpa [hba, haz]
      · simp [hzero b hbF hba]
    · change 0 ≤ f (X b) - r * g (X b)
      exact sub_nonneg.mpr ((le_div_iff₀ (hgpS b hbS hbF)).mp
        (hmin b (Finset.mem_sdiff.mpr ⟨hbS, hbF⟩)))
  let G := insert q (F.erase a)
  have hGc : G.card = k := by
    have hpos := Finset.card_pos.mpr ⟨a, ha⟩
    simp [G, hqF, Finset.card_erase_of_mem ha, hb.1.2.1]
    rw [hb.1.2.1] at hpos
    omega
  have hGz : ∀ b ∈ G, h (X b) = 0 := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hqz
    · exact hzero b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1
  have hnz : h ≠ 0 := by intro he; have := haz; rw [he] at this; norm_num at this
  have hlabels := gp_zero_labels X hgp hGc h hnz hGz
  have hGs : SupportingIn X S G := by
    refine ⟨Finset.insert_subset hqS ((Finset.erase_subset _ _).trans hb.1.1), hGc, h, hGz, ?_⟩
    intro b hbS hbG
    apply lt_of_le_of_ne (hnon b hbS)
    intro he
    apply hbG
    rw [← hlabels]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩
  have hne : G ≠ F := fun he => hqF (he ▸ Finset.mem_insert_self q (F.erase a))
  exact ⟨r, hnon, hb.2.2 G hGs hne h hGz (fun b hbS hbG => by
    apply lt_of_le_of_ne (hnon b hbS)
    intro he
    apply hbG
    rw [← hlabels]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩)⟩

/-- The old facet is exactly the hyperplane section after stacking beyond it. -/
lemma beyond_section (X : Config n k) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} {p : Fin n} (hc : k + 1 ≤ S.card)
    (hb : BeyondOnly X S F p) (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hg : ∀ a ∈ F, g (X a) = 0) (hpS : ∀ a ∈ S, a ∉ F → 0 < g (X a)) :
    convexHull ℝ (X '' (↑(insert p S) : Set (Fin n))) ∩ {y | g y = 0} =
      convexHull ℝ (X '' (F : Set (Fin n))) := by
  classical
  obtain ⟨q, hqS, hqF⟩ := supporting_extra_label X hc hb.1
  let T := insert q F
  have hTc : T.card = k + 1 := by simp [T, hqF, hb.1.2.1]
  let B : AffineBasis T ℝ (Fin k → ℝ) :=
    ⟨fun i => X i, hgp T (by omega), by
      rw [show Set.range (fun i : T => X i) = X '' (T : Set (Fin n)) by ext y; simp]
      exact gp_span X hgp T (by omega)⟩
  let iq : T := ⟨q, Finset.mem_insert_self _ _⟩
  have hform : g = g (X q) • B.coord iq := by
    apply AffineMap.ext_on (gp_span X hgp T (by omega))
    rintro _ ⟨b, hbT, rfl⟩
    rcases Finset.mem_insert.mp hbT with heq | hbF
    · subst b
      change g (B iq) = g (X q) * B.coord iq (B iq)
      rw [B.coord_apply_eq]; simp; rfl
    · let ib : T := ⟨b, Finset.mem_insert_of_mem hbF⟩
      have hne : iq ≠ ib := fun he => hqF (by
        have eq : q = b := congrArg Subtype.val he
        simpa only [eq] using hbF)
      change g (X b) = g (X q) * B.coord iq (B ib)
      rw [B.coord_apply_ne hne, hg b hbF, mul_zero]
  apply Set.Subset.antisymm
  · rintro y ⟨hy, hgy⟩
    change g y = 0 at hgy
    have hqy : B.coord iq y = 0 := by
      rw [hform] at hgy
      change g (X q) * B.coord iq y = 0 at hgy
      exact (mul_eq_zero.mp hgy).resolve_left (hpS q hqS hqF).ne'
    have hcoords : ∀ i, 0 ≤ B.coord i y := by
      intro i
      by_cases hiq : i = iq
      · simpa [hiq, hqy]
      have hiF : (i : Fin n) ∈ F := (Finset.mem_insert.mp i.property).resolve_left
        (fun he => hiq (Subtype.ext he))
      have hii : B.coord i (X i) = 1 := B.coord_apply_eq i
      have hif : ∀ b ∈ F, b ≠ (i : Fin n) → B.coord i (X b) = 0 := by
        intro b hb hbi
        let ib : T := ⟨b, Finset.mem_insert_of_mem hb⟩
        change B.coord i (B ib) = 0
        exact B.coord_apply_ne (show i ≠ ib from fun he => hbi (congrArg Subtype.val he).symm)
      obtain ⟨r, hrS, hrp⟩ := beyond_neighbor_form X hgp hc hb hiF g (B.coord i) hg hpS hii hif
      have hnon : ∀ b ∈ insert p S, 0 ≤ (B.coord i - r • g) (X b) := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hrp.le
        · exact hrS b hb
      have hh := hull_nonneg_form X (insert p S) (B.coord i - r • g) hnon y hy
      change 0 ≤ B.coord i y - r * g y at hh
      simpa [hgy] using hh
    have hyT : y ∈ convexHull ℝ (X '' (T : Set (Fin n))) := by
      have he : Set.range B = X '' (T : Set (Fin n)) := by
        change Set.range (fun i : T => X i) = X '' (T : Set (Fin n))
        ext z; simp
      rw [← he, B.convexHull_eq_nonneg_coord]
      exact hcoords
    have hz := hull_zero_cut X T (B.coord iq) (fun b hbT => by
      let ib : T := ⟨b, hbT⟩
      change 0 ≤ B.coord iq (B ib)
      by_cases he : iq = ib
      · rw [he, B.coord_apply_eq]; norm_num
      · rw [B.coord_apply_ne he]) hyT hqy
    apply labels_hull_mono X ?_ hz
    intro b hb
    obtain ⟨hbT, hbz⟩ := Finset.mem_filter.mp hb
    rcases Finset.mem_insert.mp hbT with heq | hbF
    · subst b
      have : B.coord iq (X q) = 1 := B.coord_apply_eq iq
      linarith
    · exact hbF
  · intro y hy
    exact ⟨labels_hull_mono X (hb.1.1.trans (Finset.subset_insert _ _)) hy,
      hull_form_zero X F g hg y hy⟩

/-- Section-only extension of the layer-two-b supporting-facet avoidance proof. -/
lemma section_avoids_supporting (X : Config n k) (hgp : GeneralPosition X) {S τ F : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g) (hsec : convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | g y = 0} =
      convexHull ℝ (X '' (τ : Set (Fin n)))) (hF : SupportingIn X S F) :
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
    hsec ▸ ⟨hyS, hgy⟩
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

end Laminar
