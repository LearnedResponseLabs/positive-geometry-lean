/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallRim
import Laminar.ColourBridge

/-! # Laminar, layer 6 (batch 3): the glued quadrilaterals are a disk

The glued model map is a homeomorphism of the level set onto the parabola polygon; a homeomorphism of the plane takes
the polygon to the closed unit disk and its frontier to the unit circle. -/

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- **The level set is homeomorphic to the parabola polygon**, by a map taking the hull-facet segments exactly to the
frontier. -/
theorem levelDisk_homeomorph_polygon (X : Config n 3) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (hK : Stacking X Finset.univ K) {c : Fin n → Bool} (hb : Balanced K c) :
    ∃ (P : Set Pl) (e : levelDisk X K c ≃ₜ P), Convex ℝ P ∧ (interior P).Nonempty ∧ Bornology.IsBounded P ∧
      IsClosed P ∧ ∀ x : levelDisk X K c, ((e x : Pl) ∈ frontier P ↔ (x : Fin 3 → ℝ) ∈ diskRim X K c) := by
  classical
  have hKT : TetStack Finset.univ K := tetStack_of_stacking X hgp hK
  obtain ⟨τ, Φ, inv⟩ := disk_inv_exists X hgp hK hb hKT subset_rfl
  set P := convexHull ℝ (parab '' (τ '' mixedEdges K c)) with hP
  have hVfin : (τ '' mixedEdges K c).Finite := (Set.toFinite _).image τ
  have hPcpt : IsCompact P := (hVfin.image parab).isCompact_convexHull ℝ
  have hint : (interior P).Nonempty := by
    obtain ⟨e₁, h1, e₂, h2, e₃, h3, h12, h13, h23⟩ := inv.three
    exact hull_interior_nonempty (Set.mem_image_of_mem τ h1) (Set.mem_image_of_mem τ h2)
      (Set.mem_image_of_mem τ h3) (fun h => h12 (inv.tau_inj h1 h2 h))
      (fun h => h13 (inv.tau_inj h1 h3 h)) (fun h => h23 (inv.tau_inj h2 h3 h))
  let f : levelDisk X K c → P := fun x => ⟨Φ x, by
    rw [hP, ← inv.range]; exact ⟨x, x.2, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (inv.inj x.2 y.2 (congrArg Subtype.val hxy))
  have hsurj : Function.Surjective f := by
    intro z
    have hz : (z : Pl) ∈ Φ '' levelDisk X K c := by rw [inv.range]; exact z.2
    obtain ⟨x, hx, hxz⟩ := hz
    exact ⟨⟨x, hx⟩, Subtype.ext hxz⟩
  have hcont : Continuous f :=
    Continuous.subtype_mk (inv.cont.restrict) _
  haveI : CompactSpace (levelDisk X K c) := isCompact_iff_compactSpace.mp (levelDisk_isCompact X K c)
  let e : levelDisk X K c ≃ₜ P :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hcont
  refine ⟨P, e, convex_convexHull ℝ _, hint, hPcpt.isBounded, hPcpt.isClosed, ?_⟩
  intro x
  exact rim_iff hKT hb inv x.2

/-- **The glued quadrilaterals form a topological disk** (`prop:disks`(b), LTC-18), for every balanced colouring. -/
theorem levelDisk_homeomorph_closedBall (X : Config n 3) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (hK : Stacking X Finset.univ K) {c : Fin n → Bool} (hb : Balanced K c) :
    Nonempty (levelDisk X K c ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨P, e, hc, hi, hbd, hcl, -⟩ := levelDisk_homeomorph_polygon X hgp hK hb
  obtain ⟨r, -, hrcl, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hbd
  rw [hcl.closure_eq] at hrcl
  exact ⟨e.trans ((r.image P).trans (Homeomorph.setCongr hrcl))⟩

/-- **Its boundary circle is its part on the hull facets** (`prop:disks`(b): "its boundary crosses every hull facet
once"): some homeomorphism onto the closed unit disk takes exactly the points on the hull-facet segments to the unit
circle. -/
theorem levelDisk_homeomorph_closedBall_rim (X : Config n 3) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (hK : Stacking X Finset.univ K) {c : Fin n → Bool} (hb : Balanced K c) :
    ∃ φ : levelDisk X K c ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ x : levelDisk X K c,
        ((φ x : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
          (x : Fin 3 → ℝ) ∈ diskRim X K c) := by
  obtain ⟨P, e, hc, hi, hbd, hcl, hrim⟩ := levelDisk_homeomorph_polygon X hgp hK hb
  obtain ⟨r, -, hrcl, hrfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hbd
  rw [hcl.closure_eq] at hrcl
  refine ⟨e.trans ((r.image P).trans (Homeomorph.setCongr hrcl)), fun x => ?_⟩
  rw [← hrim x, ← hrfr]
  change r (e x : Pl) ∈ r '' frontier P ↔ _
  exact r.injective.mem_set_image

end Laminar
