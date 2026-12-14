/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SeparatorCertificates
noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma boundary_support (X : Config n k) (hgp : GeneralPosition X) (S : Finset (Fin n))
    (hc : k + 1 ≤ S.card) {y : Fin k → ℝ}
    (hy : y ∉ interior (convexHull ℝ (X '' (S : Set (Fin n))))) :
    ∃ f : (Fin k → ℝ) →ᵃ[ℝ] ℝ, f ≠ 0 ∧ f y = 0 ∧ ∀ a ∈ S, 0 ≤ f (X a) := by
  have hI := gp_hull_interior X hgp S hc
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open (convex_convexHull ℝ _).interior isOpen_interior hy
  have hn : ∀ x ∈ convexHull ℝ (X '' (S : Set (Fin n))), f y ≤ f x := by
    intro x hx
    apply closure_minimal (fun z hz => (hf z hz).le) (isClosed_Ici.preimage f.continuous)
    simpa [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hI]
      using subset_closure hx
  let g : (Fin k → ℝ) →ᵃ[ℝ] ℝ := f.toLinearMap.toAffineMap - AffineMap.const ℝ _ (f y)
  refine ⟨g, ?_, sub_self _, fun a ha => sub_nonneg.mpr (hn _ (subset_convexHull ℝ _ ⟨a, ha, rfl⟩))⟩
  obtain ⟨z, hz⟩ := hI
  intro he
  have he' : g z = 0 := congrArg (fun q : (Fin k → ℝ) →ᵃ[ℝ] ℝ => q z) he
  change f z - f y = 0 at he'
  linarith [hf z hz]

lemma gp_not_mem_small_hull (X : Config n k) (hgp : GeneralPosition X) {T : Finset (Fin n)}
    (hc : T.card ≤ k) {a : Fin n} (ha : a ∉ T) :
    X a ∉ convexHull ℝ (X '' (T : Set (Fin n))) := by
  classical
  let U := insert a T
  have hi := hgp U (by simp [U, ha]; omega)
  let aU : U := ⟨a, Finset.mem_insert_self _ _⟩
  intro hh
  have hh' : X aU ∈ convexHull ℝ ((fun b : U => X b) '' {b : U | (b : Fin n) ∈ T}) := by
    apply convexHull_mono ?_ hh
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨⟨b, Finset.mem_insert_of_mem hb⟩, hb, rfl⟩
  have hhspan := convexHull_subset_affineSpan _ hh'
  have := (hi.mem_affineSpan_iff aU _).mp hhspan
  exact ha this

/-- In general position, a boundary label of a full-dimensional hull is a vertex. -/
lemma boundary_label_vertex (X : Config n k) (hgp : GeneralPosition X) {S : Finset (Fin n)}
    (hc : k + 1 ≤ S.card) {a : Fin n}
    (ha : X a ∉ interior (convexHull ℝ (X '' (S : Set (Fin n))))) :
    X a ∉ convexHull ℝ (X '' (↑(S.erase a) : Set (Fin n))) := by
  classical
  obtain ⟨f, hf, hfa, hnon⟩ := boundary_support X hgp S hc ha
  intro hh
  have hcut := hull_zero_cut X (S.erase a) f
    (fun b hb => hnon b (Finset.mem_erase.mp hb).2) hh hfa
  apply gp_not_mem_small_hull X hgp (T := (S.erase a).filter fun b => f (X b) = 0) ?_ ?_ hcut
  · apply (Finset.card_le_card ?_).trans (gp_zero_card X hgp f hf)
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
  · simp

/-- A proper exposed face of a simplex section lies outside the ambient hull's interior. -/
lemma section_face_not_interior (X : Config n k) {S τ : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hz : ∀ a ∈ τ, g (X a) = 0)
    (hsec : convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | g y = 0} =
      convexHull ℝ (X '' (τ : Set (Fin n))))
    (f : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hf : ∀ a ∈ τ, 0 ≤ f (X a))
    {q : Fin n} (hq : q ∈ τ) (hqp : 0 < f (X q)) {y : Fin k → ℝ}
    (hyg : g y = 0) (hyf : f y = 0) :
    y ∉ interior (convexHull ℝ (X '' (S : Set (Fin n)))) := by
  intro hy
  let l : ℝ →ᵃ[ℝ] (Fin k → ℝ) := AffineMap.lineMap y (X q)
  have hlg (t : ℝ) : g (l t) = 0 := by
    dsimp [l]
    rw [g.apply_lineMap, hyg, hz q hq]
    simp [AffineMap.lineMap_apply]
  have hn : ∀ t ∈ l ⁻¹' convexHull ℝ (X '' (S : Set (Fin n))), 0 ≤ (f.comp l) t := by
    intro t ht
    apply hull_nonneg_form X τ f hf
    rw [← hsec]
    exact ⟨ht, hlg t⟩
  have hi : (0 : ℝ) ∈ interior (l ⁻¹' convexHull ℝ (X '' (S : Set (Fin n)))) := by
    apply interior_maximal (Set.preimage_mono interior_subset)
      (l.continuous_of_finiteDimensional.isOpen_preimage _ isOpen_interior)
    simpa [l] using hy
  have hh := affine_pos_on_interior (f.comp l) hn (p := 1) (by simpa [l] using hqp) hi
  simpa [l, hyf] using hh

/-- A cross-section through at least two independent labels has only hull vertices as its labels. -/
lemma section_labels_vertices (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X)
    {S τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g)
    (hsec : convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | g y = 0} =
      convexHull ℝ (X '' (τ : Set (Fin n)))) :
    ∀ a ∈ τ, X a ∉ convexHull ℝ (X '' (↑(S.erase a) : Set (Fin n))) := by
  classical
  intro a ha
  apply boundary_label_vertex X hgp (split_card_lower X hw)
  obtain ⟨p, _, hp⟩ := hw.2.2.2.1
  have hpτ : p ∉ τ := fun h => hp.ne' (hw.2.2.1 p h)
  obtain ⟨q, hq, hqa⟩ : ∃ q ∈ τ, q ≠ a := by
    by_contra! hn
    have hsub : τ ⊆ {a} := by intro q hq; simpa using hn q hq
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    have := hw.2.1
    omega
  obtain ⟨f, hfq, hf⟩ := gp_facet_coord X hgp hw.2.1 hpτ hq
  apply section_face_not_interior X hw.2.2.1 hsec f ?_ hq (by rw [hfq]; norm_num)
    (hw.2.2.1 a ha) (hf a ha hqa.symm)
  intro b hb
  by_cases he : b = q
  · simpa [he, hfq]
  · simp [hf b hb he]

theorem separatingIn_iff_section (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X)
    {S τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g) :
    SeparatingIn X S τ ↔
      convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | g y = 0} = convexHull ℝ (X '' (τ : Set (Fin n))) := by
  exact ⟨separating_section X hgp hw, fun hsec =>
    ⟨hw.1, hw.2.1, section_labels_vertices X hk hgp hw hsec, g, hw.2.2.1,
      hw.2.2.2.1, hw.2.2.2.2.1, hsec⟩⟩
end Laminar
