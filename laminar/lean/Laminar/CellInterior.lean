/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CellSides
noncomputable section
open Set Topology
namespace Laminar

section Interior
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

lemma affine_pos_on_interior (f : V →ᵃ[ℝ] ℝ) {C : Set V}
    (hn : ∀ x ∈ C, 0 ≤ f x) {p : V} (hp : 0 < f p) {y : V}
    (hy : y ∈ interior C) : 0 < f y := by
  have hy0 := hn y (interior_subset hy)
  by_contra hh
  have hz : f y = 0 := le_antisymm (le_of_not_gt hh) hy0
  have hsurj : Function.Surjective f := by
    intro r
    refine ⟨AffineMap.lineMap y p (r / f p), ?_⟩
    rw [f.apply_lineMap, hz]
    simp [AffineMap.lineMap_apply, div_mul_cancel₀ r hp.ne']
  have ho := f.isOpenMap f.continuous_of_finiteDimensional hsurj
  have him : f '' C ⊆ Ici 0 := by rintro _ ⟨x, hx, rfl⟩; exact hn x hx
  have hi := interior_mono him (ho.image_interior_subset C ⟨y, hy, rfl⟩)
  simpa [hz] using hi

lemma affine_zero_in_interior (f : V →ᵃ[ℝ] ℝ) {C : Set V} (hc : Convex ℝ C)
    (hne : (interior C).Nonempty) {p q : V} (hp : p ∈ C) (hq : q ∈ C)
    (hfp : f p < 0) (hfq : 0 < f q) : ∃ y ∈ interior C, f y = 0 := by
  have hcl := hc.closure_interior_eq_closure_of_nonempty_interior hne
  have hpos : ∃ y ∈ interior C, 0 < f y := by
    by_contra h
    push_neg at h
    have hs : closure (interior C) ⊆ f ⁻¹' Iic 0 :=
      closure_minimal h (isClosed_Iic.preimage f.continuous_of_finiteDimensional)
    have := hs (hcl.symm ▸ subset_closure hq)
    exact (not_le_of_gt hfq) this
  have hneg : ∃ y ∈ interior C, f y < 0 := by
    by_contra h
    push_neg at h
    have hs : closure (interior C) ⊆ f ⁻¹' Ici 0 :=
      closure_minimal h (isClosed_Ici.preimage f.continuous_of_finiteDimensional)
    have := hs (hcl.symm ▸ subset_closure hp)
    exact (not_le_of_gt hfp) this
  obtain ⟨u, hu, hfu⟩ := hneg
  obtain ⟨v, hv, hfv⟩ := hpos
  exact (hc.interior.affine_image f).ordConnected.out ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨hfu.le, hfv.le⟩

/-- A vector-space chart for the affine span used in intrinsic interior. -/
lemma intrinsicInterior_chart (C : Set V) {p : V} (hp : p ∈ C) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (g : W →ᵃ[ℝ] V),
      g '' (g ⁻¹' C) = C ∧ intrinsicInterior ℝ C = g '' interior (g ⁻¹' C) := by
  let A := affineSpan ℝ C
  let p' : A := ⟨p, subset_affineSpan ℝ C hp⟩
  letI : Nonempty A := ⟨p'⟩
  let e := (AffineIsometryEquiv.constVSub ℝ p').symm
  let g : A.direction →ᵃ[ℝ] V := A.subtype.comp e.toAffineEquiv.toAffineMap
  refine ⟨A.direction, inferInstance, inferInstance, inferInstance, g, ?_, ?_⟩
  · apply subset_antisymm (image_preimage_subset _ _)
    intro x hx
    refine ⟨e.symm ⟨x, subset_affineSpan ℝ C hx⟩, ?_, ?_⟩ <;> simpa [g]
  · have he : interior (g ⁻¹' C) = e ⁻¹' interior ((↑) ⁻¹' C : Set A) := by
      simpa only [g, AffineMap.coe_comp, AffineSubspace.coe_subtype,
        AffineIsometryEquiv.coe_toHomeomorph, AffineIsometryEquiv.coe_toAffineEquiv,
        AffineEquiv.coe_toAffineMap, Set.preimage_comp] using
        (e.toHomeomorph.preimage_interior ((Subtype.val : A → V) ⁻¹' C)).symm
    rw [he]
    change (Subtype.val : A → V) '' interior ((↑) ⁻¹' C : Set A) =
      ((Subtype.val : A → V) ∘ e) '' _
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e.symm y, by simpa using hy, by simp⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e z, hz, rfl⟩

lemma affine_pos_on_intrinsicInterior (f : V →ᵃ[ℝ] ℝ) {C : Set V}
    (hn : ∀ x ∈ C, 0 ≤ f x) {p : V} (hp : p ∈ C) (hfp : 0 < f p)
    {y : V} (hy : y ∈ intrinsicInterior ℝ C) : 0 < f y := by
  obtain ⟨W, _, _, _, g, hC, hI⟩ := intrinsicInterior_chart C hp
  rw [hI] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨q, hq, heq⟩ : p ∈ g '' (g ⁻¹' C) := hC.symm ▸ hp
  apply affine_pos_on_interior (f.comp g) (fun x hx => hn _ hx) (p := q) ?_ hz
  simpa [heq] using hfp

lemma affine_zero_in_intrinsicInterior (f : V →ᵃ[ℝ] ℝ) {C : Set V} (hc : Convex ℝ C)
    {p q : V} (hp : p ∈ C) (hq : q ∈ C) (hfp : f p < 0) (hfq : 0 < f q) :
    ∃ y ∈ intrinsicInterior ℝ C, f y = 0 := by
  obtain ⟨W, _, _, _, g, hC, hI⟩ := intrinsicInterior_chart C hp
  have hne := (Set.Nonempty.intrinsicInterior hc ⟨p, hp⟩)
  rw [hI, image_nonempty] at hne
  obtain ⟨u, hu, heu⟩ : p ∈ g '' (g ⁻¹' C) := hC.symm ▸ hp
  obtain ⟨v, hv, hev⟩ : q ∈ g '' (g ⁻¹' C) := hC.symm ▸ hq
  obtain ⟨z, hz, hfz⟩ := affine_zero_in_interior (f.comp g) (hc.affine_preimage g) hne hu hv
    (by simpa [heu] using hfp) (by simpa [hev] using hfq)
  exact ⟨g z, hI.symm ▸ ⟨z, hz, rfl⟩, hfz⟩
end Interior
end Laminar
