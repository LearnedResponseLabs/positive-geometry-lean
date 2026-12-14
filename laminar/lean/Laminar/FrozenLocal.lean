/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenDefs
import Laminar.BisectionAffine

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

/-- Coordinate forms of a full-dimensional general-position simplex. -/
lemma frozen_simplex_coord (X : Config n k) (hgp : GeneralPosition X)
    {T : Finset (Fin n)} (hT : T.card = k + 1) {a : Fin n} (ha : a ∈ T) :
    ∃ f : (Fin k → ℝ) →ᵃ[ℝ] ℝ, f (X a) = 1 ∧ ∀ b ∈ T, b ≠ a → f (X b) = 0 := by
  classical
  let B : AffineBasis T ℝ (Fin k → ℝ) :=
    ⟨fun i => X i, hgp T (by omega), by
      rw [show Set.range (fun i : T => X i) = X '' (T : Set (Fin n)) by ext y; simp]
      exact gp_span X hgp T (by omega)⟩
  let i : T := ⟨a, ha⟩
  refine ⟨B.coord i, ?_, ?_⟩
  · change B.coord i (B i) = 1
    exact B.coord_apply_eq i
  intro b hb hba
  let j : T := ⟨b, hb⟩
  change B.coord i (B j) = 0
  exact B.coord_apply_ne (show i ≠ j from fun he => hba (congrArg Subtype.val he).symm)

lemma frozen_hull_nonneg (X : Config n k) (T : Finset (Fin n))
    (f : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hf : ∀ a ∈ T, 0 ≤ f (X a)) :
    ∀ z ∈ convexHull ℝ (X '' (T : Set (Fin n))), 0 ≤ f z := by
  apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage f)
  rintro _ ⟨a, ha, rfl⟩
  exact hf a ha

lemma frozen_coord_pos (X : Config n k) {T : Finset (Fin n)} {a : Fin n}
    (f : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hfa : f (X a) = 1)
    (hf : ∀ b ∈ T, b ≠ a → f (X b) = 0) {z : Fin k → ℝ}
    (hz : z ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))) : 0 < f z := by
  apply affine_pos_on_interior f (frozen_hull_nonneg X T f ?_) (by rw [hfa]; norm_num) hz
  intro b hb
  by_cases he : b = a
  · simp [he, hfa]
  · simp [hf b hb he]

lemma frozen_interior_not_mem (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X)
    {T : Finset (Fin n)} (hT : T.card = k + 1) {p : Fin n}
    (hp : X p ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))) : p ∉ T := by
  classical
  intro hpT
  obtain ⟨a, ha, hap⟩ : ∃ a ∈ T, a ≠ p := by
    by_contra! hn
    have hsub : T ⊆ {p} := by intro a ha; simpa using hn a ha
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega
  obtain ⟨f, hfa, hf⟩ := frozen_simplex_coord X hgp hT ha
  have hpos := frozen_coord_pos X f hfa hf hp
  rw [hf p hpT hap.symm] at hpos
  exact (lt_irrefl 0) hpos

/-- The two strict signs on a cell whose extra points are in the simplex hull already occur on its vertices. -/
lemma frozen_split_vertex_signs (X : Config n k) {T A τ : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hin : ∀ a ∈ A, X a ∈ convexHull ℝ (X '' (T : Set (Fin n))))
    (hw : SplitWitness X (T ∪ A) inh τ g) :
    (∃ x ∈ T, 0 < g (X x)) ∧ (∃ y ∈ T, g (X y) < 0) := by
  constructor
  · by_contra! hn
    obtain ⟨a, ha, hga⟩ := hw.2.2.2.1
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (not_lt_of_ge (hn a ha)) hga
    · have hh := frozen_hull_nonneg X T (-g) (by intro b hb; simpa using hn b hb) _ (hin a ha)
      change 0 ≤ -g (X a) at hh
      linarith
  · by_contra! hn
    obtain ⟨a, ha, hga⟩ := hw.2.2.2.2.1
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (not_lt_of_ge (hn a ha)) hga
    · have hh := frozen_hull_nonneg X T g hn _ (hin a ha)
      linarith

lemma frozen_avoids_pair (X : Config n k) {C τ : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g) {x y : Fin n}
    (hx : 0 < g (X x)) (hy : g (X y) < 0) :
    ∀ F ∈ inh, x ∉ F ∨ y ∉ F := by
  classical
  intro F hF
  by_contra! hn
  obtain ⟨z, hz, hgz⟩ := affine_zero_in_intrinsicInterior g
    (convex_convexHull ℝ (X '' (F : Set (Fin n))))
    (subset_convexHull ℝ _ ⟨y, hn.2, rfl⟩)
    (subset_convexHull ℝ _ ⟨x, hn.1, rfl⟩) hy hx
  exact hw.2.2.2.2.2 F hF z hz hgz

lemma frozen_facet_erase {T F : Finset (Fin n)} (hT : T.card = k + 1)
    (hFT : F ⊆ T) (hF : F.card = k) {x : Fin n} (hx : x ∈ T) (hxF : x ∉ F) :
    F = T.erase x := by
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    exact Finset.mem_erase.mpr ⟨fun he => hxF (he ▸ ha), hFT ha⟩
  · rw [Finset.card_erase_of_mem hx, hT, hF]
    omega

lemma frozen_inh_card_le_two {T : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    (hT : T.card = k + 1) (hinh : ∀ F ∈ inh, F ⊆ T ∧ F.card = k)
    {x y : Fin n} (hx : x ∈ T) (hy : y ∈ T)
    (hav : ∀ F ∈ inh, x ∉ F ∨ y ∉ F) : inh.card ≤ 2 := by
  have hsub : inh ⊆ {T.erase x, T.erase y} := by
    intro F hF
    rcases hav F hF with h | h
    · simp [frozen_facet_erase hT (hinh F hF).1 (hinh F hF).2 hx h]
    · simp [frozen_facet_erase hT (hinh F hF).1 (hinh F hF).2 hy h]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma frozen_terminal_of_three (X : Config n k) {T A : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} (hT : T.card = k + 1)
    (hin : ∀ a ∈ A, X a ∈ convexHull ℝ (X '' (T : Set (Fin n))))
    (hinh : ∀ F ∈ inh, F ⊆ T ∧ F.card = k) (hi : 3 ≤ inh.card) :
    Terminal X (T ∪ A) inh := by
  intro τ ⟨g, hw⟩
  obtain ⟨⟨x, hx, hxp⟩, ⟨y, hy, hyn⟩⟩ := frozen_split_vertex_signs X hin hw
  have := frozen_inh_card_le_two hT hinh hx hy (frozen_avoids_pair X hw hxp hyn)
  omega

/-- A pair of vertices, together with an interior point, determines an admissible split
when the pair contains the vertices opposite all inherited facets. -/
lemma frozen_pair_split (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X)
    {T : Finset (Fin n)} {p x y : Fin n} {inh : Finset (Finset (Fin n))}
    (hT : T.card = k + 1) (hp : X p ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    (hinh : ∀ F ∈ inh, F ⊆ T ∧ F.card = k) (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y)
    (hav : ∀ F ∈ inh, x ∉ F ∨ y ∉ F) :
    AdmissibleSplit X (insert p T) inh (insert p ((T.erase x).erase y)) := by
  classical
  obtain ⟨f, hfx, hf⟩ := frozen_simplex_coord X hgp hT hx
  obtain ⟨h, hhy, hh⟩ := frozen_simplex_coord X hgp hT hy
  have hfp := frozen_coord_pos X f hfx hf hp
  have hhp := frozen_coord_pos X h hhy hh hp
  let g : (Fin k → ℝ) →ᵃ[ℝ] ℝ := h (X p) • f - f (X p) • h
  have gx : g (X x) = h (X p) := by
    change h (X p) * f (X x) - f (X p) * h (X x) = _
    rw [hfx, hh x hx hxy]; ring
  have gy : g (X y) = -f (X p) := by
    change h (X p) * f (X y) - f (X p) * h (X y) = _
    rw [hhy, hf y hy hxy.symm]; ring
  have gz : ∀ a ∈ T, a ≠ x → a ≠ y → g (X a) = 0 := by
    intro a ha hax hay
    change h (X p) * f (X a) - f (X p) * h (X a) = _
    rw [hf a ha hax, hh a ha hay]; ring
  have hpT := frozen_interior_not_mem X hk hgp hT hp
  have hyx : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  refine ⟨g, ?_, ?_, ?_, ⟨x, Finset.mem_insert_of_mem hx, by simpa [gx] using hhp⟩,
    ⟨y, Finset.mem_insert_of_mem hy, by rw [gy]; linarith⟩, ?_⟩
  · exact Finset.insert_subset_insert _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  · rw [Finset.card_insert_of_notMem (fun h => hpT ((Finset.erase_subset _ _)
        ((Finset.erase_subset _ _) h))), Finset.card_erase_of_mem hyx, Finset.card_erase_of_mem hx, hT]
    omega
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · change h (X a) * f (X a) - f (X a) * h (X a) = 0
      ring
    · exact gz a (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2
        (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Finset.mem_erase.mp ha).1
  · intro F hF z hz
    rcases hav F hF with hxF | hyF
    · have he := frozen_facet_erase hT (hinh F hF).1 (hinh F hF).2 hx hxF
      have hyF : y ∈ F := by rw [he]; exact hyx
      have hn : ∀ a ∈ F, 0 ≤ (-g) (X a) := by
        intro a ha
        by_cases hay : a = y
        · subst a; change 0 ≤ -g (X y); rw [gy]; linarith
        · have hax : a ≠ x := fun he => hxF (he ▸ ha)
          simp [gz a ((hinh F hF).1 ha) hax hay]
      have hh := affine_pos_on_intrinsicInterior (-g) (frozen_hull_nonneg X F (-g) hn)
        (subset_convexHull ℝ _ ⟨y, hyF, rfl⟩) (by change 0 < -g (X y); rw [gy]; linarith) hz
      change 0 < -g z at hh
      linarith
    · have he := frozen_facet_erase hT (hinh F hF).1 (hinh F hF).2 hy hyF
      have hxF : x ∈ F := by rw [he]; exact Finset.mem_erase.mpr ⟨hxy, hx⟩
      have hn : ∀ a ∈ F, 0 ≤ g (X a) := by
        intro a ha
        by_cases hax : a = x
        · subst a; rw [gx]; exact hhp.le
        · have hay : a ≠ y := fun he => hyF (he ▸ ha)
          simp [gz a ((hinh F hF).1 ha) hax hay]
      exact (affine_pos_on_intrinsicInterior g (frozen_hull_nonneg X F g hn)
        (subset_convexHull ℝ _ ⟨x, hxF, rfl⟩) (by rw [gx]; exact hhp) hz).ne'

/-- The omitted vertices of an inherited family of simplex facets. -/
def frozenOmissions (T : Finset (Fin n)) (inh : Finset (Finset (Fin n))) : Finset (Fin n) :=
  T.filter fun x => T.erase x ∈ inh

lemma frozen_omissions_image {T : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    (hT : T.card = k + 1) (hinh : ∀ F ∈ inh, F ⊆ T ∧ F.card = k) :
    (frozenOmissions T inh).image T.erase = inh := by
  classical
  apply Finset.Subset.antisymm
  · intro F hF
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hF
    exact (Finset.mem_filter.mp hx).2
  · intro F hF
    obtain ⟨x, hx, hxF⟩ : ∃ x ∈ T, x ∉ F := by
      by_contra! hn
      have := Finset.card_le_card hn
      have := (hinh F hF).2
      omega
    have he := frozen_facet_erase hT (hinh F hF).1 (hinh F hF).2 hx hxF
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, he ▸ hF⟩, he.symm⟩

lemma frozen_omissions_card {T : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    (hT : T.card = k + 1) (hinh : ∀ F ∈ inh, F ⊆ T ∧ F.card = k) :
    (frozenOmissions T inh).card = inh.card := by
  classical
  calc
    (frozenOmissions T inh).card = ((frozenOmissions T inh).image T.erase).card := by
      symm
      apply Finset.card_image_iff.mpr
      intro x hx y hy he
      exact (Finset.erase_inj T (Finset.mem_filter.mp hx).1).mp he
    _ = inh.card := congrArg Finset.card (frozen_omissions_image hT hinh)

lemma frozen_pair_exists {T : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    (hk : 1 ≤ k) (hT : T.card = k + 1) (hinh : ∀ F ∈ inh, F ⊆ T ∧ F.card = k)
    (hi : inh.card ≤ 2) : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ∀ F ∈ inh, x ∉ F ∨ y ∉ F := by
  classical
  obtain ⟨U, hQU, hUT, hUc⟩ := Finset.exists_subsuperset_card_eq
    (show frozenOmissions T inh ⊆ T from Finset.filter_subset _ _)
    (show (frozenOmissions T inh).card ≤ 2 by rw [frozen_omissions_card hT hinh]; exact hi)
    (show 2 ≤ T.card by omega)
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hUc
  refine ⟨x, hUT (by simp), y, hUT (by simp), hxy, ?_⟩
  intro F hF
  rw [← frozen_omissions_image hT hinh] at hF
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hF
  have haU := hQU ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at haU
  rcases haU with rfl | rfl <;> simp

theorem simplex_points_terminal_iff (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X)
    {T A : Finset (Fin n)} {inh : Finset (Finset (Fin n))} (hT : T.card = k + 1) (hA : A.Nonempty)
    (hin : ∀ a ∈ A, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    (hinh : ∀ F ∈ inh, F ⊆ T ∧ F.card = k) :
    Terminal X (T ∪ A) inh ↔ 3 ≤ inh.card := by
  constructor
  · intro ht
    by_contra! hn
    obtain ⟨x, hx, y, hy, hxy, hav⟩ := frozen_pair_exists hk hT hinh (by omega)
    obtain ⟨p, hpA⟩ := hA
    obtain ⟨g, hw⟩ := frozen_pair_split X hk hgp hT (hin p hpA) hinh hx hy hxy hav
    apply ht (insert p ((T.erase x).erase y)) ⟨g, ?_⟩
    have hsub : insert p T ⊆ T ∪ A := Finset.insert_subset (Finset.mem_union_right _ hpA) Finset.subset_union_left
    exact ⟨hw.1.trans hsub, hw.2.1, hw.2.2.1,
      hw.2.2.2.1.imp (fun _ h => ⟨hsub h.1, h.2⟩),
      hw.2.2.2.2.1.imp (fun _ h => ⟨hsub h.1, h.2⟩), hw.2.2.2.2.2⟩
  · exact frozen_terminal_of_three X hT (fun a ha => interior_subset (hin a ha)) hinh

theorem simplex_point_admissible_iff (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X)
    {T : Finset (Fin n)} {p : Fin n} {inh : Finset (Finset (Fin n))} (hT : T.card = k + 1)
    (hp : X p ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    (hinh : ∀ F ∈ inh, F ⊆ T ∧ F.card = k) (τ : Finset (Fin n)) :
    AdmissibleSplit X (insert p T) inh τ ↔
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ τ = insert p ((T.erase x).erase y) ∧ ∀ F ∈ inh, x ∉ F ∨ y ∉ F := by
  classical
  constructor
  · rintro ⟨g, hw⟩
    have hin : ∀ a ∈ ({p} : Finset (Fin n)), X a ∈ convexHull ℝ (X '' (T : Set (Fin n))) := by
      intro a ha; simpa only [Finset.mem_singleton.mp ha] using interior_subset hp
    have hw' : SplitWitness X (T ∪ {p}) inh τ g := by simpa only [Finset.union_singleton] using hw
    obtain ⟨⟨x, hx, hxp⟩, ⟨y, hy, hyn⟩⟩ := frozen_split_vertex_signs X hin hw'
    have hxy : x ≠ y := by intro he; subst y; linarith
    refine ⟨x, hx, y, hy, hxy, ?_, frozen_avoids_pair X hw hxp hyn⟩
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      rcases Finset.mem_insert.mp (hw.1 ha) with rfl | haT
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨
          (fun he => by subst a; have := hw.2.2.1 y ha; linarith),
          Finset.mem_erase.mpr ⟨(fun he => by subst a; have := hw.2.2.1 x ha; linarith), haT⟩⟩)
    · have hpT := frozen_interior_not_mem X hk hgp hT hp
      rw [Finset.card_insert_of_notMem (fun h => hpT ((Finset.erase_subset _ _)
          ((Finset.erase_subset _ _) h))), Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
          Finset.card_erase_of_mem hx, hT, hw.2.1]
      omega
  · rintro ⟨x, hx, y, hy, hxy, rfl, hav⟩
    exact frozen_pair_split X hk hgp hT hp hinh hx hy hxy hav

end Laminar
