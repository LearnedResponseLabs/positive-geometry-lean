/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFacesCap

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

lemma stackFaces_separating_of_faces (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X)
    {S τ : Finset (Fin n)} (hτS : τ ⊆ S) (hτc : τ.card = k) (hnf : ¬ HullFaceIn X S τ)
    (hfaces : ∀ u ∈ τ, HullFaceIn X S (τ.erase u)) : SeparatingIn X S τ := by
  classical
  have hSc : k + 2 ≤ S.card := by
    by_contra h
    exact hnf (hullFace_small X hgp (by omega) hτS)
  obtain ⟨p, hpS, hpτ⟩ : ∃ p ∈ S, p ∉ τ := by
    by_contra! h
    have := Finset.card_le_card h
    omega
  let T := insert p τ
  have hTc : T.card = k + 1 := by simp [T, hpτ, hτc]
  let B : AffineBasis T ℝ (Fin k → ℝ) :=
    ⟨fun i => X i, hgp T (by omega), by
      rw [show Set.range (fun i : T => X i) = X '' (T : Set (Fin n)) by ext y; simp]
      exact gp_span X hgp T (by omega)⟩
  let ip : T := ⟨p, Finset.mem_insert_self _ _⟩
  let g := B.coord ip
  have hgpval : g (X p) = 1 := B.coord_apply_eq ip
  have hgz : ∀ a ∈ τ, g (X a) = 0 := by
    intro a ha
    let ia : T := ⟨a, Finset.mem_insert_of_mem ha⟩
    change B.coord ip (B ia) = 0
    apply B.coord_apply_ne
    intro he
    have he' : p = a := congrArg Subtype.val he
    exact hpτ (he'.symm ▸ ha)
  have hgnz : g ≠ 0 := by
    intro he
    have hz : g (X p) = 0 := by rw [he]; rfl
    linarith
  have hlabels := gp_zero_labels X hgp hτc g hgnz hgz
  obtain ⟨q, hqS, hqg⟩ : ∃ q ∈ S, g (X q) < 0 := by
    by_contra! h
    apply hnf
    refine ⟨hτS, g, hgz, ?_⟩
    intro a ha hn
    apply lt_of_le_of_ne (h a ha)
    intro he
    apply hn
    rw [← hlabels]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩
  have hw : SplitWitness X S ∅ τ g := by
    refine ⟨hτS, hτc, hgz, ⟨p, hpS, by rw [hgpval]; norm_num⟩, ⟨q, hqS, hqg⟩, ?_⟩
    intro F hF; simp at hF
  apply (separatingIn_iff_section X hk hgp hw).mpr
  apply Set.Subset.antisymm
  · rintro y ⟨hy, hgy⟩
    have hcoords : ∀ i : T, 0 ≤ B.coord i y := by
      intro i
      by_cases hip : i = ip
      · subst i; exact (show g y = 0 from hgy).ge
      have hip' : (i : Fin n) ≠ p := fun he => hip (Subtype.ext he)
      have hiτ : (i : Fin n) ∈ τ := (Finset.mem_insert.mp i.property).resolve_left hip'
      obtain ⟨hRS, f, hfz, hfp⟩ := hfaces i hiτ
      have hfi : 0 < f (X i) := hfp i (hτS hiτ) (by simp)
      have hform : f = f (X i) • B.coord i + f (X p) • g := by
        apply AffineMap.ext_on (gp_span X hgp T (by omega))
        rintro _ ⟨a, ha, rfl⟩
        change f (X a) = f (X i) * B.coord i (X a) + f (X p) * g (X a)
        rcases Finset.mem_insert.mp ha with hap | haτ
        · subst a
          have hz : B.coord i (X p) = 0 := by
            change B.coord i (B ip) = 0
            exact B.coord_apply_ne hip
          rw [hz, hgpval]; ring
        · by_cases hai : a = (i : Fin n)
          · subst a
            rw [show B.coord i (X i) = 1 from B.coord_apply_eq i, hgz i hiτ]; ring
          · let ia : T := ⟨a, Finset.mem_insert_of_mem haτ⟩
            have hz : B.coord i (X a) = 0 := by
              change B.coord i (B ia) = 0
              exact B.coord_apply_ne (show i ≠ ia from fun he => hai (congrArg Subtype.val he).symm)
            rw [hfz a (Finset.mem_erase.mpr ⟨hai, haτ⟩), hz, hgz a haτ]; ring
      have hnon : ∀ a ∈ S, 0 ≤ f (X a) := by
        intro a ha
        by_cases haR : a ∈ τ.erase i
        · exact (hfz a haR).ge
        · exact (hfp a ha haR).le
      have hfy := hull_nonneg_form X S f hnon y hy
      rw [hform] at hfy
      change 0 ≤ f (X i) * B.coord i y + f (X p) * g y at hfy
      rw [show g y = 0 from hgy, mul_zero, add_zero] at hfy
      exact nonneg_of_mul_nonneg_right hfy hfi
    have hB : Set.range B = X '' (T : Set (Fin n)) := by
      change Set.range (fun i : T => X i) = X '' (T : Set (Fin n))
      ext z; simp
    have hyT : y ∈ convexHull ℝ (X '' (T : Set (Fin n))) := by
      rw [← hB, B.convexHull_eq_nonneg_coord]
      exact hcoords
    have hnon : ∀ a ∈ T, 0 ≤ g (X a) := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rw [hgpval]; norm_num
      · rw [hgz a ha]
    have hcut := hull_zero_cut X T g hnon hyT hgy
    apply labels_hull_mono X ?_ hcut
    intro a ha
    obtain ⟨haT, haz⟩ := Finset.mem_filter.mp ha
    rcases Finset.mem_insert.mp haT with rfl | haτ
    · rw [hgpval] at haz; norm_num at haz
    · exact haτ
  · intro y hy
    exact ⟨labels_hull_mono X hτS hy, hull_form_zero X τ g hgz y hy⟩

lemma stackFaces_faces_of_separating (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X)
    {S τ : Finset (Fin n)} (hs : SeparatingIn X S τ) :
    ∀ u ∈ τ, HullFaceIn X S (τ.erase u) := by
  classical
  obtain ⟨hτS, hτc, _, g, hgz, hpos, hneg, hsection⟩ := hs
  have hw : SplitWitness X S ∅ τ g := by
    refine ⟨hτS, hτc, hgz, hpos, hneg, ?_⟩
    intro F hF; simp at hF
  obtain ⟨p, hpS, hpg⟩ := hpos
  have hpτ : p ∉ τ := fun hh => hpg.ne' (hgz p hh)
  intro u hu
  obtain ⟨f, hfu, hfz⟩ := gp_facet_coord X hgp hτc hpτ hu
  let R := τ.erase u
  have hRτ : R ⊆ τ := Finset.erase_subset _ _
  have hRne : R.Nonempty := Finset.card_pos.mp (by
    change 0 < (τ.erase u).card
    rw [Finset.card_erase_of_mem hu, hτc]; omega)
  have hHne : (convexHull ℝ (X '' (R : Set (Fin n)))).Nonempty := by
    obtain ⟨a, ha⟩ := hRne
    exact ⟨X a, subset_convexHull ℝ _ ⟨a, ha, rfl⟩⟩
  obtain ⟨y, hy⟩ := (intrinsicInterior_nonempty (convex_convexHull ℝ _)).mpr hHne
  have hyg : g y = 0 := hull_form_zero X R g (fun a ha => hgz a (hRτ ha)) y (intrinsicInterior_subset hy)
  have hyf : f y = 0 := hull_form_zero X R f
    (fun a ha => hfz a (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1) y (intrinsicInterior_subset hy)
  have hfn : ∀ a ∈ τ, 0 ≤ f (X a) := by
    intro a ha
    by_cases hau : a = u
    · simpa [hau, hfu]
    · rw [hfz a ha hau]
  have hybd := section_face_not_interior X hgz hsection f hfn hu (by rw [hfu]; norm_num) hyg hyf
  obtain ⟨l, hlnz, hly, hln⟩ := boundary_support X hgp S (split_card_lower X hw) hybd
  have hlz : ∀ a ∈ R, l (X a) = 0 := by
    intro a ha
    have hla := hln a (hτS (hRτ ha))
    by_contra hn
    have hpos : 0 < l (X a) := lt_of_le_of_ne hla (fun he => hn he.symm)
    have hh := affine_pos_on_intrinsicInterior l
      (hull_nonneg_form X R l (fun b hb => hln b (hτS (hRτ hb))))
      (subset_convexHull ℝ _ ⟨a, ha, rfl⟩) hpos hy
    linarith
  let Z := S.filter fun a => l (X a) = 0
  have hZ : HullFaceIn X S Z := by
    refine ⟨Finset.filter_subset _ _, l, ?_, ?_⟩
    · intro a ha; exact (Finset.mem_filter.mp ha).2
    · intro a ha hn
      exact lt_of_le_of_ne (hln a ha) (fun he => hn (Finset.mem_filter.mpr ⟨ha, he.symm⟩))
  have hZc : Z.card ≤ k := (Finset.card_le_card (show Z ⊆ Finset.univ.filter (fun a => l (X a) = 0) by
    intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)).trans
      (gp_zero_card X hgp l hlnz)
  exact hullFace_subface X hgp hZ (by omega)
    (fun a ha => Finset.mem_filter.mpr ⟨hτS (hRτ ha), hlz a ha⟩)

theorem separatingIn_iff_faces (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X) (S τ : Finset (Fin n)) :
    SeparatingIn X S τ ↔
      τ ⊆ S ∧ τ.card = k ∧ ¬ HullFaceIn X S τ ∧ ∀ u ∈ τ, HullFaceIn X S (τ.erase u) := by
  constructor
  · intro hs
    refine ⟨hs.1, hs.2.1, ?_, stackFaces_faces_of_separating X hk hgp hs⟩
    intro hf
    exact supporting_not_separating X hgp ((hullFace_supporting X hs.2.1).mp hf) hs
  · rintro ⟨hτS, hτc, hnf, hf⟩
    exact stackFaces_separating_of_faces X hk hgp hτS hτc hnf hf

end Laminar
