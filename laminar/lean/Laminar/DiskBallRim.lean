/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallInduct
import Laminar.DiskTree

/-! # Laminar, layer 6 (batch 3): the rim

The map of the last stage takes the hull-facet segments exactly onto the sides of the polygon, hence exactly onto its
frontier. -/

noncomputable section
namespace Laminar
variable {n : ℕ}

section
variable {X : Config n 3} {c : Fin n → Bool}

/-- A hull facet of a stage carries the segment joining the midpoints of its two edges of mixed colour. -/
lemma face_edges {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hKT : TetStack S K) (hb : Balanced K c)
    {F : Finset (Fin n)} (hF : F ∈ boundaryFaces K) :
    ∃ e e', e ∈ mixedEdges K c ∧ e' ∈ mixedEdges K c ∧ e ⊆ F ∧ e' ⊆ F ∧ e ≠ e' ∧
      (∀ x ∈ mixedEdges K c, x ⊆ F → x = e ∨ x = e') ∧
      tileLevel X F c = segment ℝ (emidE X e) (emidE X e') := by
  obtain ⟨A₀, B₀, hne, hset⟩ := Set.ncard_eq_two.mp (boundaryFace_mixed_ncard_gen hKT hb hF)
  have hA₀ : A₀ ∈ {e | e ∈ mixedEdges K c ∧ e ⊆ F} := by rw [hset]; simp
  have hB₀ : B₀ ∈ {e | e ∈ mixedEdges K c ∧ e ⊆ F} := by rw [hset]; simp
  have hall : ∀ x ∈ mixedEdges K c, x ⊆ F → x = A₀ ∨ x = B₀ := by
    intro x hx hxf
    have : x ∈ {e | e ∈ mixedEdges K c ∧ e ⊆ F} := ⟨hx, hxf⟩
    rw [hset] at this
    simpa using this
  refine ⟨A₀, B₀, hA₀.1, hB₀.1, hA₀.2, hB₀.2, hne, hall, ?_⟩
  obtain ⟨u, a, b, hua, hub, hab, hA, hB, hFF⟩ :=
    disk_pair_decompose hA₀.1.1 hB₀.1.1 hF.1 (disk_pair_union hA₀.1.1 hB₀.1.1 hF.1 hA₀.2 hB₀.2 hne)
  have hca : c u ≠ c a := (disk_mixed_pair.mp (hA ▸ hA₀.1)).2.2
  have hcb : c u ≠ c b := (disk_mixed_pair.mp (hB ▸ hB₀.1)).2.2
  rw [hA, hB, hFF, tileLevel_face X hua hub hab hca hcb, emidE_pair X hua, emidE_pair X hub]

lemma lerp_mem_face_gen {K : Finset (Finset (Fin n))} {F' e e' : Finset (Fin n)} (he : e ∈ mixedEdges K c)
    (he' : e' ∈ mixedEdges K c) (hef : e ⊆ F') (hef' : e' ⊆ F') {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) • emidE X e + θ • emidE X e' ∈ tileLevel X F' c := by
  have hmem : ∀ {e : Finset (Fin n)}, e ∈ mixedEdges K c → e ⊆ F' → emidE X e ∈ tileLevel X F' c := by
    intro e he hef
    obtain ⟨x, y, rfl, hx, hy, -, -, hxT, hyT⟩ := disk_mixed_pair_exists he
    have hxy : x ≠ y := by rintro rfl; rw [hx] at hy; exact absurd hy (by simp)
    rw [emidE_pair X hxy, emid_eq_midpoint, diskLevel_hull]
    exact subset_convexHull ℝ _ ⟨x, hef (by simp), y, hef (by simp), hx, hy, rfl⟩
  have hconv : Convex ℝ (tileLevel X F' c) := diskLevel_convex X F' c
  exact hconv (hmem he hef) (hmem he' hef') (sub_nonneg.mpr h1) h0 (by ring)

lemma tileLevel_face_sub {K : Finset (Finset (Fin n))} {F' : Finset (Fin n)} (hF' : F' ∈ boundaryFaces K) :
    tileLevel X F' c ⊆ levelDisk X K c := by
  obtain ⟨-, U, ⟨hU, hFU⟩, -⟩ := hF'
  exact (disk_level_mono X hFU c).trans (tileLevel_subset_levelDisk X hU c)

theorem rim_iff {K : Finset (Finset (Fin n))} (hKT : TetStack Finset.univ K) (hb : Balanced K c)
    {τ : Finset (Fin n) → ℝ} {Φ : (Fin 3 → ℝ) → Pl} (inv : DiskInv X c K τ Φ)
    {x : Fin 3 → ℝ} (hx : x ∈ levelDisk X K c) :
    Φ x ∈ frontier (convexHull ℝ (parab '' (τ '' mixedEdges K c))) ↔ x ∈ diskRim X K c := by
  set E := mixedEdges K c with hEdef
  constructor
  · intro hfr
    have hVfin : (τ '' E).Finite := (Set.toFinite E).image τ
    have hint : (interior (convexHull ℝ (parab '' (τ '' E)))).Nonempty := by
      obtain ⟨e₁, h1, e₂, h2, e₃, h3, h12, h13, h23⟩ := inv.three
      exact hull_interior_nonempty (Set.mem_image_of_mem τ h1) (Set.mem_image_of_mem τ h2)
        (Set.mem_image_of_mem τ h3) (fun h => h12 (inv.tau_inj h1 h2 h))
        (fun h => h13 (inv.tau_inj h1 h3 h)) (fun h => h23 (inv.tau_inj h2 h3 h))
    have hvert : ∀ t ∈ τ '' E, ∃ t', IsSide (τ '' E) t t' ∨ IsSide (τ '' E) t' t := by
      rintro _ ⟨e, he, rfl⟩
      obtain ⟨hc2, ⟨T, hT, heT⟩, -⟩ := id he
      obtain ⟨x', y', hxy, rfl⟩ := Finset.card_eq_two.mp hc2
      obtain ⟨F, hF, hxF, hyF⟩ := tile_edge_boundary hKT hT (heT (by simp)) (heT (by simp)) hxy
      obtain ⟨e₁, e₂, h1, h2, h1F, h2F, h12, hall, -⟩ := face_edges (X := X) hKT hb hF
      have hsub : ({x', y'} : Finset (Fin n)) ⊆ F := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      rcases hall _ he hsub with rfl | rfl
      · exact ⟨τ e₂, inv.side1 F hF _ h1 e₂ h2 h1F h2F h12⟩
      · exact ⟨τ e₁, (inv.side1 F hF e₁ h1 _ h2 h1F h2F h12).symm⟩
    obtain ⟨t, t', hs, hseg⟩ := frontier_subset_sides hVfin hint hvert _ hfr
    obtain ⟨e, he, rfl⟩ := hs.1
    obtain ⟨e', he', rfl⟩ := hs.2.1
    have hF' := inv.side2 e he e' he' hs
    have hee : e ≠ e' := fun h => hs.2.2.1 (by rw [h])
    have hsub1 : e ⊆ e ∪ e' := Finset.subset_union_left
    have hsub2 : e' ⊆ e ∪ e' := Finset.subset_union_right
    have haff := inv.aff _ hF' e he e' he' hsub1 hsub2 hee
    obtain ⟨α, β, hα, hβ, hαβ, hz⟩ := hseg
    have hα' : α = 1 - β := by linarith
    subst hα'
    have hzmem := lerp_mem_face_gen (X := X) (c := c) he he' hsub1 hsub2 hβ (by linarith)
    have hzL : _ ∈ levelDisk X K c := tileLevel_face_sub hF' hzmem
    have hΦ := haff β hβ (by linarith)
    have : x = (1 - β) • emidE X e + β • emidE X e' := by
      apply inv.inj hx hzL
      rw [hΦ]; exact hz.symm
    rw [this]
    exact Set.mem_iUnion₂.mpr ⟨_, hF', hzmem⟩
  · intro hrim
    obtain ⟨F, hF, hxF⟩ := Set.mem_iUnion₂.mp hrim
    obtain ⟨e, e', he, he', hef, hef', hne, -, hseg⟩ := face_edges (X := X) hKT hb hF
    rw [hseg] at hxF
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hxF
    have hα' : α = 1 - β := by linarith
    subst hα'
    have haff := inv.aff F hF e he e' he' hef hef' hne β hβ (by linarith)
    rw [haff]
    have hside := inv.side1 F hF e he e' he' hef hef' hne
    rcases hside with hs | hs
    · exact side_subset_frontier hs ⟨1 - β, β, by linarith, hβ, by ring, rfl⟩
    · exact side_subset_frontier hs ⟨β, 1 - β, hβ, by linarith, by ring, by rw [add_comm]⟩

end

end Laminar
