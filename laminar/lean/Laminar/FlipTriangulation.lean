/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipPlanar

set_option maxHeartbeats 1000000

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma flip_triangle_diagonal (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    (C t : Finset (Fin n)) (hC : 4 ≤ C.card) (ht : t.card = 3) (htC : t ⊆ C) :
    ∃ τ g, SplitWitness X C ∅ τ g ∧ τ ⊆ t ∧ ∀ a ∈ t, 0 ≤ g (X a) := by
  classical
  obtain ⟨p,hp,hpt⟩ := Finset.exists_mem_notMem_of_card_lt_card (show t.card < C.card by omega)
  have hout : X p ∉ convexHull ℝ (X '' (t : Set (Fin n))) := by
    intro hm
    have havoid : (t : Set (Fin n)) ⊆ {a | a ≠ p} := by
      intro a ha he
      subst a
      exact hpt ha
    exact hcp p (convexHull_mono (Set.image_mono havoid) hm)
  obtain ⟨l,u,hlu,hlt⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (((t.finite_toSet.image X).isCompact_convexHull ℝ).isClosed) hout
  let g := l.toLinearMap.toAffineMap - AffineMap.const ℝ (Fin 2 → ℝ) u
  have hgp' : g (X p) < 0 := sub_neg.mpr hlu
  have hgt (a) (ha : a ∈ t) : 0 < g (X a) :=
    sub_pos.mpr (hlt (X a) (subset_convexHull ℝ _ ⟨a,ha,rfl⟩))
  have hgnz : g ≠ 0 := by intro he; simpa [he] using hgp'
  obtain ⟨F,f,hFt,hFc,hfz,hfp,_,hfy⟩ := stackFaces_supporting_form X hgp t (by omega)
    g hgnz (fun a ha => (hgt a ha).le) (X p)
  obtain ⟨a,ha,haF⟩ := Finset.exists_mem_notMem_of_card_lt_card (show F.card < t.card by omega)
  refine ⟨F,f,⟨hFt.trans htC,hFc,hfz,⟨a,htC ha,hfp a ha haF⟩,
    ⟨p,hp,lt_of_le_of_lt hfy hgp'⟩,fun F hF => False.elim (Finset.notMem_empty F hF)⟩,hFt,?_⟩
  intro a ha
  by_cases haF : a ∈ F
  · rw [hfz a haF]
  · exact (hfp a ha haF).le

lemma flip_triangles_one_side (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {C τ t : Finset (Fin n)} {T : Finset (Finset (Fin n))}
    {g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X C ∅ τ g)
    (ht : t ∈ T) (htcard : t.card = 3) (hτt : τ ⊆ t) (htpos : ∀ a ∈ t, 0 ≤ g (X a))
    (hsub : ∀ u ∈ T, u ⊆ C) (hcard : ∀ u ∈ T, u.card = 3)
    (hdis : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      Disjoint (interior (convexHull ℝ (X '' (u : Set (Fin n)))))
        (interior (convexHull ℝ (X '' (v : Set (Fin n)))))) :
    ∀ u ∈ T, u ⊆ childPts X C τ g ∨ u ⊆ childPts X C τ (-g) := by
  classical
  intro u hu
  have hside : (∀ a ∈ u, 0 ≤ g (X a)) ∨ (∀ a ∈ u, g (X a) ≤ 0) := by
    by_cases hut : u = t
    · subst u; exact Or.inl htpos
    by_cases hp : ∃ a ∈ u, 0 < g (X a)
    · left
      obtain ⟨a,ha,hpa⟩ := hp
      intro b hb
      by_contra hnb
      have hnb' : g (X b) < 0 := lt_of_not_ge hnb
      obtain ⟨y,hy,hgy⟩ := affine_zero_in_interior g (convex_convexHull ℝ _)
        (gp_hull_interior X hgp u (by rw [hcard u hu]))
        (subset_convexHull ℝ _ ⟨b,hb,rfl⟩) (subset_convexHull ℝ _ ⟨a,ha,rfl⟩) hnb' hpa
      have hyC := labels_hull_mono X (hsub u hu) (interior_subset hy)
      have hyτ : y ∈ convexHull ℝ (X '' (τ : Set (Fin n))) := by
        rw [← flip_planar_split_section X hgp hcp hw]
        exact ⟨hyC,hgy⟩
      have hd := (hdis u hu t ht hut).closure_right isOpen_interior
      have hcl : closure (interior (convexHull ℝ (X '' (t : Set (Fin n))))) =
          convexHull ℝ (X '' (t : Set (Fin n))) := by
        rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
          (gp_hull_interior X hgp t (by rw [htcard]))]
        exact ((t.finite_toSet.image X).isCompact_convexHull ℝ).isClosed.closure_eq
      rw [hcl] at hd
      exact Set.disjoint_left.mp hd hy (labels_hull_mono X hτt hyτ)
    · right
      push_neg at hp
      exact hp
  rcases hside with hside | hside
  · exact Or.inl (fun a ha => (childPts_mem_iff X hgp hw a).mpr ⟨hsub u hu ha,hside a ha⟩)
  · exact Or.inr (fun a ha => (childPts_mem_iff X hgp (splitWitness_neg X hw) a).mpr
      ⟨hsub u hu ha,by simpa using hside a ha⟩)

/-- The closure step in `fills_child`, using only the partition of tile labels into closed halfspaces. -/
lemma flip_fills_filter_child (X : Config n 2) {C τ : Finset (Fin n)}
    {T : Finset (Finset (Fin n))} {g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C ∅ τ g) (hfill : Fills X C T)
    (hpart : ∀ u ∈ T, u ⊆ childPts X C τ g ∨ u ⊆ childPts X C τ (-g)) :
    Fills X (childPts X C τ g) (T.filter (fun u => u ⊆ childPts X C τ g)) := by
  classical
  let T₁ := T.filter (fun u => u ⊆ childPts X C τ g)
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_subset (fun t ht => labels_hull_mono X (Finset.mem_filter.mp ht).2)
  intro y hy
  obtain ⟨p,hp,hpg⟩ := hw.2.2.2.1
  have hpC : X p ∈ convexHull ℝ (X '' (C : Set (Fin n))) := subset_convexHull ℝ _ ⟨p,hp,rfl⟩
  have hyC := labels_hull_mono X (childPts_subset X hw) hy
  have hyg := child_hull_nonneg X hw y hy
  have hs : openSegment ℝ (X p) y ⊆ ⋃ t ∈ T₁, convexHull ℝ (X '' (t : Set (Fin n))) := by
    rintro z ⟨a,b,ha,hb,hab,rfl⟩
    have hzC := (convex_convexHull ℝ _) hpC hyC ha.le hb.le hab
    have hzg : 0 < g (a • X p+b • y) := by
      rw [affine_combo g _ _ a b hab]
      exact add_pos_of_pos_of_nonneg (mul_pos ha hpg) (mul_nonneg hb.le hyg)
    rw [← hfill] at hzC
    obtain ⟨t,ht,hz⟩ := Set.mem_iUnion₂.mp hzC
    rcases hpart t ht with htp | htn
    · exact Set.mem_iUnion₂.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,htp⟩,hz⟩
    · have hn := child_hull_nonneg X (splitWitness_neg X hw) _
        (labels_hull_mono X htn hz)
      change 0 ≤ -g (a • X p+b • y) at hn
      exact False.elim (by linarith)
  exact closure_minimal hs (tiles_closed X T₁)
    (segment_subset_closure_openSegment (right_mem_segment ℝ (X p) y))

lemma flip_fills_nonempty (X : Config n 2) {C : Finset (Fin n)}
    {T : Finset (Finset (Fin n))} (hC : C.Nonempty) (hf : Fills X C T) : T.Nonempty := by
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨a,ha⟩ := hC
  have hx : X a ∈ convexHull ℝ (X '' (C : Set (Fin n))) := subset_convexHull ℝ _ ⟨a,ha,rfl⟩
  rw [← hf] at hx
  simpa [he] using hx

lemma flip_triangulation_on_tiling (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X) :
    ∀ (C : Finset (Fin n)) (inh T : Finset (Finset (Fin n))),
      Reached X C inh → 3 ≤ C.card →
      (∀ t ∈ T, t ⊆ C) → (∀ t ∈ T, t.card = 3) → Fills X C T →
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v →
        Disjoint (interior (convexHull ℝ (X '' (u : Set (Fin n)))))
          (interior (convexHull ℝ (X '' (v : Set (Fin n)))))) →
      ∃ Sp, Tiling X C inh T Sp := by
  classical
  intro C
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    intro inh T hr hC hsub hcard hfill hdis
    have hTn := flip_fills_nonempty X (Finset.card_pos.mp (by omega : 0 < C.card)) hfill
    by_cases hc : C.card ≤ 3
    · have htC : ∀ t ∈ T, t = C := by
        intro t ht
        exact Finset.eq_of_subset_of_card_le (hsub t ht) (by rw [hcard t ht]; exact hc)
      have he : T = {C} := by
        ext t
        constructor
        · intro ht; simpa using htC t ht
        · intro ht
          have he := Finset.mem_singleton.mp ht
          subst t
          obtain ⟨u,hu⟩ := hTn
          exact htC u hu ▸ hu
      rw [he]
      exact ⟨∅,Tiling.leaf (terminal_of_card_le X inh hc)⟩
    · obtain ⟨t,ht⟩ := hTn
      obtain ⟨τ,g,hw,hτt,htpos⟩ := flip_triangle_diagonal X hgp hcp C t (by omega)
        (hcard t ht) (hsub t ht)
      have hpart := flip_triangles_one_side X hgp hcp hw ht (hcard t ht) hτt htpos hsub hcard hdis
      have hpart₂ : ∀ u ∈ T, u ⊆ childPts X C τ (-g) ∨ u ⊆ childPts X C τ (- -g) := by
        intro u hu; simpa only [neg_neg] using (hpart u hu).symm
      let T₁ := T.filter (fun u => u ⊆ childPts X C τ g)
      let T₂ := T.filter (fun u => u ⊆ childPts X C τ (-g))
      have hw' := splitWitness_reached X hgp hr hw (flip_planar_split_separating X hgp hcp hw)
      obtain ⟨Sp₁,h₁⟩ := ih _ (childPts_ssubset X hw') (childInh X C inh τ g) T₁
        (Reached.split hr hw') (child_card_lower X hw')
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun u hu => hcard u (Finset.mem_filter.mp hu).1)
        (flip_fills_filter_child X hw hfill hpart)
        (fun u hu v hv => hdis u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
      obtain ⟨Sp₂,h₂⟩ := ih _ (childPts_ssubset X (splitWitness_neg X hw'))
        (childInh X C inh τ (-g)) T₂ (Reached.split hr (splitWitness_neg X hw'))
        (child_card_lower X (splitWitness_neg X hw'))
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun u hu => hcard u (Finset.mem_filter.mp hu).1)
        (flip_fills_filter_child X (splitWitness_neg X hw) hfill hpart₂)
        (fun u hu v hv => hdis u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
      have he : T₁ ∪ T₂ = T := by
        ext u
        simp only [T₁,T₂,Finset.mem_union,Finset.mem_filter]
        constructor
        · rintro (h|h) <;> exact h.1
        · intro hu
          rcases hpart u hu with hp | hn
          · exact Or.inl ⟨hu,hp⟩
          · exact Or.inr ⟨hu,hn⟩
      rw [← he]
      exact ⟨_,Tiling.split hw' h₁ h₂⟩

theorem planar_tiling_iff (X : Config n 2) (hn : 3 ≤ n) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    (T : Finset (Finset (Fin n))) :
    (∃ Sp, Tiling X Finset.univ ∅ T Sp) ↔ IsTriangulation X T := by
  constructor
  · rintro ⟨Sp,ht⟩
    exact flip_planar_tiling_triangulation X hn hgp hcp ht
  · rintro ⟨hcard,hfill,hdis⟩
    exact flip_triangulation_on_tiling X hgp hcp Finset.univ ∅ T Reached.root
      (by simpa using hn) (fun t _ => Finset.subset_univ t) hcard hfill hdis

end Laminar
