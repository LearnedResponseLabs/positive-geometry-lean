/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskIntersection
import Laminar.SectionCount
import Mathlib.Analysis.Convex.GaugeRescale

noncomputable section
namespace Laminar
open Set Topology

lemma disk_slice_interior {s : Set (Fin 3 → ℝ)} (hc : Convex ℝ s)
    (hi : (interior s).Nonempty) (h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ)
    {a b : Fin 3 → ℝ} (ha : a ∈ s) (hb : b ∈ s) (hpa : 0 < h a) (hnb : h b < 0) :
    ∃ q ∈ interior s, h q = 0 := by
  obtain ⟨z, hz⟩ := hi
  rcases lt_trichotomy (h z) 0 with hn | he | hp
  · exact ⟨crossPt h a z, hc.openSegment_self_interior_subset_interior ha hz
      (crossPt_mem_openSegment h a z hpa hn), crossPt_zero h a z (by linarith)⟩
  · exact ⟨z, hz, he⟩
  · exact ⟨crossPt h z b, hc.openSegment_interior_self_subset_interior hz hb
      (crossPt_mem_openSegment h z b hp hnb), crossPt_zero h z b (by linarith)⟩

lemma disk_slice_homeomorph {s : Set (Fin 3 → ℝ)} (hc : Convex ℝ s)
    (hk : IsCompact s) (h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hl : h.linear ≠ 0)
    {q : Fin 3 → ℝ} (hq : q ∈ interior s) (hz : h q = 0) :
    Nonempty ({x | x ∈ s ∧ h x = 0} ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let V := LinearMap.ker h.linear
  have hr : Module.finrank ℝ V = 2 := by
    have hh := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    have hd : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    dsimp [V]
    omega
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] V := LinearEquiv.ofFinrankEq _ _ (by simp [hr])
  let g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 3 → ℝ) := V.subtype.comp e.toLinearMap
  let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] (Fin 3 → ℝ) :=
    (AffineEquiv.vaddConst ℝ q).toAffineMap.comp g.toAffineMap
  have hf : ∀ x, f x = g x + q := fun _ => rfl
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  have hgc := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hg)
  have hfc : IsClosedEmbedding f := by
    exact (Homeomorph.addRight q).isClosedEmbedding.comp hgc
  have hfzero : ∀ x, h (f x) = 0 := by
    intro x
    rw [hf, ← vadd_eq_add, h.map_vadd]
    have hv : h.linear (g x) = 0 := (e x).property
    simpa only [hv, hz, vadd_eq_add, zero_add]
  let t := f ⁻¹' s
  have htc : Convex ℝ t := hc.affine_preimage f
  have htk : IsCompact t := hfc.isProperMap.isCompact_preimage hk
  have hti : (interior t).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    apply hfc.continuous.continuousAt.preimage_mem_nhds
    simpa only [hf, map_zero, zero_add] using mem_interior_iff_mem_nhds.mp hq
  have himage : f '' t = {x | x ∈ s ∧ h x = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, hfzero y⟩
    · rintro ⟨hx, hxh⟩
      have hv : h.linear (x - q) = 0 := by
        have hh := h.linearMap_vsub x q
        simpa only [vsub_eq_sub, hxh, hz, sub_self] using hh
      let v : V := ⟨x - q, hv⟩
      have heq : f (e.symm v) = x := by
        rw [hf]
        change ((e (e.symm v) : V) : Fin 3 → ℝ) + q = x
        simp [v]
      exact ⟨e.symm v, show f (e.symm v) ∈ s from heq.symm ▸ hx, heq⟩
  obtain ⟨r, _, hrball, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    htc hti htk.isBounded
  rw [htk.isClosed.closure_eq] at hrball
  exact ⟨((hfc.isEmbedding.homeomorphImage t).trans (Homeomorph.setCongr himage)).symm.trans
    ((r.image t).trans (Homeomorph.setCongr hrball))⟩

theorem planeSection_homeomorph_closedBall (X : Config n 3) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (hK : Stacking X Finset.univ K) {c : Fin n → Bool} (hb : Balanced K c)
    {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hs : StrictlySeparates X h c) :
    Nonempty (planeSection X Finset.univ h ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  classical
  have ht := tetStack_of_stacking X hgp hK
  obtain ⟨T, hT⟩ := ht.nonempty
  have hT4 := ht.tile_card T hT
  have hI := hgp T (by omega)
  have hspan : affineSpan ℝ (Set.range (fun a : T => X a)) = ⊤ := by
    apply hI.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    simpa using hT4
  let s := convexHull ℝ (X '' (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)))
  have hc : Convex ℝ s := convex_convexHull _ _
  have hi : (interior s).Nonempty := by
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    apply top_unique
    rw [← hspan]
    apply affineSpan_mono
    rintro _ ⟨a, rfl⟩
    exact ⟨a, by simp, rfl⟩
  have hk : IsCompact s := ((Finset.finite_toSet _).image X).isCompact_convexHull ℝ
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (T.filter fun a => c a = true).card by
    rw [hb.filter_card ht true hT]; omega)
  obtain ⟨b, hbb⟩ := Finset.card_pos.mp (show 0 < (T.filter fun b => c b = false).card by
    rw [hb.filter_card ht false hT]; omega)
  have hpa := (hs a).1 (Finset.mem_filter.mp ha).2
  have hnb := (hs b).2 (Finset.mem_filter.mp hbb).2
  have haS : X a ∈ s := subset_convexHull ℝ _ ⟨a, by simp, rfl⟩
  have hbS : X b ∈ s := subset_convexHull ℝ _ ⟨b, by simp, rfl⟩
  obtain ⟨q, hq, hqz⟩ := disk_slice_interior hc hi h haS hbS hpa hnb
  have hl : h.linear ≠ 0 := by
    intro he
    have hh := h.linearMap_vsub (X a) (X b)
    rw [he] at hh
    simp only [LinearMap.zero_apply, vsub_eq_sub] at hh
    linarith
  exact disk_slice_homeomorph hc hk h hl hq hqz

end Laminar
