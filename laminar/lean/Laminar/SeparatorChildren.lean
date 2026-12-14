/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SeparatorDisjoint
noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma interior_child_of_pos (X : Config n k) {S τ : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g)
    (hsec : convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | g y = 0} = convexHull ℝ (X '' (τ : Set (Fin n))))
    {y : Fin k → ℝ} (hy : y ∈ interior (convexHull ℝ (X '' (S : Set (Fin n))))) (hgy : 0 < g y) :
    y ∈ interior (convexHull ℝ (X '' (childPts X S τ g : Set (Fin n)))) := by
  rw [child_hull_eq_halfspace X hw hsec, interior_inter]
  refine ⟨hy, ?_⟩
  exact interior_maximal (fun z hz => by exact (le_of_lt hz : 0 ≤ g z))
    (isOpen_Ioi.preimage g.continuous_of_finiteDimensional) (show y ∈ g ⁻¹' Set.Ioi 0 from hgy)

lemma separator_interior_zero (X : Config n k) (hgp : GeneralPosition X) {S τ : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g) :
    ∃ y ∈ interior (convexHull ℝ (X '' (S : Set (Fin n)))), g y = 0 := by
  obtain ⟨p,hp,hpg⟩ := hw.2.2.2.1
  obtain ⟨q,hq,hqg⟩ := hw.2.2.2.2.1
  exact affine_zero_in_interior g (convex_convexHull ℝ _) (gp_hull_interior X hgp S (split_card_lower X hw))
    (subset_convexHull ℝ _ ⟨q,hq,rfl⟩) (subset_convexHull ℝ _ ⟨p,hp,rfl⟩) hqg hpg

lemma proper_section_face_boundary (X : Config n k) (hgp : GeneralPosition X) {S τ T : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g) (hτ : SeparatingIn X S τ)
    (hT : T ⊆ τ) (hne : T ≠ τ) {y : Fin k → ℝ}
    (hy : y ∈ convexHull ℝ (X '' (T : Set (Fin n)))) :
    y ∉ interior (convexHull ℝ (X '' (S : Set (Fin n)))) := by
  classical
  obtain ⟨a,ha,haT⟩ : ∃ a ∈ τ, a ∉ T := by
    by_contra! h
    exact hne (Finset.Subset.antisymm hT h)
  obtain ⟨p,_,hp⟩ := hw.2.2.2.1
  have hpτ : p ∉ τ := fun h => hp.ne' (hw.2.2.1 p h)
  obtain ⟨f,hfa,hf⟩ := gp_facet_coord X hgp hw.2.1 hpτ ha
  apply section_face_not_interior X hw.2.2.1 (separating_section X hgp hw hτ) f ?_ ha
    (by rw [hfa]; norm_num) (hull_form_zero X T g (fun b hb => hw.2.2.1 b (hT hb)) y hy)
    (hull_form_zero X T f (fun b hb => hf b (hT hb) (fun he => haT (he ▸ hb))) y hy)
  intro b hb
  by_cases he : b = a
  · simpa [he,hfa]
  · simp [hf b hb he]

/-- A separating cut introduces no new vertices among its retained labels. -/
lemma child_vertex_parent (X : Config n k) (hgp : GeneralPosition X) {S τ : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g) (hτ : SeparatingIn X S τ)
    {a : Fin n} (ha : a ∈ childPts X S τ g)
    (hv : X a ∉ convexHull ℝ (X '' (↑((childPts X S τ g).erase a) : Set (Fin n)))) :
    X a ∉ convexHull ℝ (X '' (↑(S.erase a) : Set (Fin n))) := by
  classical
  by_cases haτ : a ∈ τ
  · exact hτ.2.2.1 a haτ
  have hga : 0 < g (X a) := (Finset.mem_filter.mp ((Finset.mem_union.mp ha).resolve_right haτ)).2
  intro hh
  have hp : ∃ b ∈ S.erase a, 0 < g (X b) := by
    by_contra! hn
    have h := hull_nonneg_form X (S.erase a) (-g) (fun b hb => by change 0 ≤ -g (X b); linarith [hn b hb]) _ hh
    change 0 ≤ -g (X a) at h
    linarith
  obtain ⟨q,hq,hqg⟩ := hw.2.2.2.2.1
  have hqa : q ≠ a := by intro he; subst q; linarith
  have ht : τ ⊆ S.erase a := by
    intro b hb
    exact Finset.mem_erase.mpr ⟨fun he => haτ (he ▸ hb), hw.1 hb⟩
  have hwe : SplitWitness X (S.erase a) ∅ τ g :=
    ⟨ht,hw.2.1,hw.2.2.1,hp,⟨q,Finset.mem_erase.mpr ⟨hqa,hq⟩,hqg⟩,
      by intro F hF; exact False.elim (Finset.notMem_empty _ hF)⟩
  have hse : convexHull ℝ (X '' (↑(S.erase a) : Set (Fin n))) ∩ {y | g y = 0} =
      convexHull ℝ (X '' (τ : Set (Fin n))) := by
    apply Set.Subset.antisymm
    · rintro y ⟨hy,hyg⟩
      rw [← separating_section X hgp hw hτ]
      exact ⟨labels_hull_mono X (Finset.erase_subset _ _) hy,hyg⟩
    · intro y hy
      exact ⟨labels_hull_mono X ht hy,hull_form_zero X τ g hw.2.2.1 y hy⟩
  apply hv
  have he : childPts X (S.erase a) τ g = (childPts X S τ g).erase a := by
    ext b
    simp only [childPts,Finset.mem_union,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro (⟨⟨hba,hb⟩,hbg⟩ | hb)
      · exact ⟨hba,Or.inl ⟨hb,hbg⟩⟩
      · exact ⟨fun he => haτ (he ▸ hb),Or.inr hb⟩
    · rintro ⟨hba,hb⟩
      rcases hb with hb | hb
      · exact Or.inl ⟨⟨hba,hb.1⟩,hb.2⟩
      · exact Or.inr hb
  rw [← he, child_hull_eq_halfspace X hwe hse]
  exact ⟨hh,hga.le⟩

lemma child_separator_section_parent (X : Config n k) (hgp : GeneralPosition X) {S τ σ : Finset (Fin n)}
    {g f : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g) (hτ : SeparatingIn X S τ)
    (hne : σ ≠ τ) (hwf : SplitWitness X (childPts X S τ g) ∅ σ f)
    (hsecf : convexHull ℝ (X '' (childPts X S τ g : Set (Fin n))) ∩ {y | f y = 0} =
      convexHull ℝ (X '' (σ : Set (Fin n)))) :
    convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | f y = 0} = convexHull ℝ (X '' (σ : Set (Fin n))) := by
  classical
  have hsec := separating_section X hgp hw hτ
  obtain ⟨p,_,hp⟩ := hw.2.2.2.1
  have hg : g ≠ 0 := by intro he; rw [he] at hp; exact (lt_irrefl 0) hp
  have hzero := gp_zero_labels X hgp hw.2.1 g hg hw.2.2.1
  have hCsub := labels_hull_mono X (childPts_subset X hw)
  apply Set.Subset.antisymm
  · rintro z ⟨hz,hzf⟩
    by_cases hzg : 0 ≤ g z
    · rw [← hsecf, child_hull_eq_halfspace X hw hsec]
      exact ⟨⟨hz,hzg⟩,hzf⟩
    have hzn : g z < 0 := lt_of_not_ge hzg
    obtain ⟨y,hy,hyf⟩ := separator_interior_zero X hgp hwf
    have hyg : 0 < g y := affine_pos_on_interior g (child_hull_nonneg X hw) hp hy
    have hyS := interior_mono hCsub hy
    have hd : 0 < g y - g z := by linarith
    let a := -g z / (g y - g z)
    let b := g y / (g y - g z)
    have ha : 0 < a := div_pos (neg_pos.mpr hzn) hd
    have hb : 0 < b := div_pos hyg hd
    have hab : a + b = 1 := by dsimp [a,b]; field_simp; ring
    let c := a • y + b • z
    have hcI : c ∈ interior (convexHull ℝ (X '' (S : Set (Fin n)))) :=
      (convex_convexHull ℝ _).openSegment_interior_self_subset_interior hyS hz ⟨a,b,ha,hb,hab,rfl⟩
    have hcg : g c = 0 := by rw [affine_combo g _ _ a b hab]; dsimp [a,b]; field_simp; ring
    have hcf : f c = 0 := by rw [affine_combo f _ _ a b hab,hyf,hzf]; ring
    have hcC : c ∈ convexHull ℝ (X '' (childPts X S τ g : Set (Fin n))) := by
      rw [child_hull_eq_halfspace X hw hsec]
      exact ⟨interior_subset hcI,hcg.ge⟩
    have hcσ : c ∈ convexHull ℝ (X '' (σ : Set (Fin n))) := hsecf ▸ ⟨hcC,hcf⟩
    have hn : ∀ i ∈ σ, 0 ≤ g (X i) := fun i hi => child_hull_nonneg X hw _
      (subset_convexHull ℝ _ ⟨i,hwf.1 hi,rfl⟩)
    have hcut := hull_zero_cut X σ g hn hcσ hcg
    let T := σ.filter fun i => g (X i) = 0
    have hT : T ⊆ τ := by
      intro i hi
      rw [← hzero]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    have hTne : T ≠ τ := by
      intro he
      apply hne
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · rw [← he]; exact Finset.filter_subset _ _
      · rw [hw.2.1,hwf.2.1]
    exact False.elim (proper_section_face_boundary X hgp hw hτ hT hTne hcut hcI)
  · intro y hy
    exact ⟨hCsub (labels_hull_mono X hwf.1 hy),hull_form_zero X σ f hwf.2.2.1 y hy⟩

theorem child_separating_iff (X : Config n k) (hgp : GeneralPosition X) {S τ σ : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g) (hτ : SeparatingIn X S τ) (hne : σ ≠ τ) :
    SeparatingIn X (childPts X S τ g) σ ↔ SeparatingIn X S σ ∧ σ ⊆ childPts X S τ g := by
  classical
  have hsec := separating_section X hgp hw hτ
  constructor
  · intro hσ
    obtain ⟨f,hwf,hsecf⟩ := separating_witness X hσ
    refine ⟨⟨hσ.1.trans (childPts_subset X hw),hσ.2.1,?_,f,hwf.2.2.1,?_,?_,
      child_separator_section_parent X hgp hw hτ hne hwf hsecf⟩,hσ.1⟩
    · intro a ha
      exact child_vertex_parent X hgp hw hτ (hσ.1 ha) (hσ.2.2.1 a ha)
    · obtain ⟨a,ha,hp⟩ := hwf.2.2.2.1
      exact ⟨a,childPts_subset X hw ha,hp⟩
    · obtain ⟨a,ha,hp⟩ := hwf.2.2.2.2.1
      exact ⟨a,childPts_subset X hw ha,hp⟩
  · rintro ⟨hσ,hsub⟩
    obtain ⟨f,hwf,hsecf⟩ := separating_witness X hσ
    have hn : ∀ i ∈ σ, 0 ≤ g (X i) := fun i hi => child_hull_nonneg X hw _
      (subset_convexHull ℝ _ ⟨i,hsub hi,rfl⟩)
    obtain ⟨p,_,hp⟩ := hw.2.2.2.1
    have hg : g ≠ 0 := by intro he; rw [he] at hp; exact (lt_irrefl 0) hp
    have hzero := gp_zero_labels X hgp hw.2.1 g hg hw.2.2.1
    obtain ⟨a,ha,hag⟩ : ∃ a ∈ σ, 0 < g (X a) := by
      by_contra! hh
      apply hne
      apply Finset.eq_of_subset_of_card_le ?_ (by rw [hσ.2.1,hτ.2.1])
      intro a ha
      rw [← hzero]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_antisymm (hh a ha) (hn a ha)⟩
    obtain ⟨y,hy,hyf⟩ := separator_interior_zero X hgp hwf
    have hyσ : y ∈ convexHull ℝ (X '' (σ : Set (Fin n))) := hsecf ▸ ⟨interior_subset hy,hyf⟩
    have hyg : 0 ≤ g y := hull_nonneg_form X σ g hn y hyσ
    let z := (1/2 : ℝ) • y + (1/2 : ℝ) • X a
    have hzS : z ∈ interior (convexHull ℝ (X '' (S : Set (Fin n)))) :=
      (convex_convexHull ℝ _).openSegment_interior_self_subset_interior hy
        (subset_convexHull ℝ _ ⟨a,hσ.1 ha,rfl⟩) ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    have hzf : f z = 0 := by rw [affine_combo f _ _ (1/2) (1/2) (by norm_num),hyf,hwf.2.2.1 a ha]; ring
    have hzg : 0 < g z := by rw [affine_combo g _ _ (1/2) (1/2) (by norm_num)]; linarith
    have hzC := interior_child_of_pos X hw hsec hzS hzg
    have hpos : ∃ b ∈ childPts X S τ g, 0 < f (X b) := by
      by_contra! hh
      obtain ⟨q,_,hq⟩ := hwf.2.2.2.2.1
      have h := affine_pos_on_interior (-f) (hull_nonneg_form X _ (-f)
        (fun i hi => by change 0 ≤ -f (X i); linarith [hh i hi])) (p := X q)
        (by change 0 < -f (X q); linarith) hzC
      change 0 < -f z at h
      linarith
    have hneg : ∃ b ∈ childPts X S τ g, f (X b) < 0 := by
      by_contra! hh
      obtain ⟨q,_,hq⟩ := hwf.2.2.2.1
      have h := affine_pos_on_interior f (hull_nonneg_form X _ f hh) hq hzC
      linarith
    refine ⟨hsub,hσ.2.1,?_,f,hwf.2.2.1,hpos,hneg,?_⟩
    · intro a ha hh
      exact hσ.2.2.1 a ha (labels_hull_mono X (Finset.erase_subset_erase _ (childPts_subset X hw)) hh)
    · apply Set.Subset.antisymm
      · rintro z ⟨hz,hzf⟩
        rw [← hsecf]
        exact ⟨labels_hull_mono X (childPts_subset X hw) hz,hzf⟩
      · intro z hz
        exact ⟨labels_hull_mono X hsub hz,hull_form_zero X σ f hwf.2.2.1 z hz⟩
end Laminar
