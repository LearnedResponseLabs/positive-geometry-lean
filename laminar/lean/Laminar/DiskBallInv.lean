/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallFace
import Laminar.DiskCycleBase
import Laminar.DiskCycleStep
import Laminar.DiskCombinatorics

/-! # Laminar, layer 6 (batch 3): the invariant of the induction along the stacking

The model of the glued quadrilaterals is built stage by stage along the stacking. A stage carries the position `τ e`
on the parabola of each edge `e` of mixed colour, and a map `Φ` of the level set of the stage, continuous and
injective, with image the hull of the corners, taking each hull-facet segment affinely onto a side. -/

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- The invariant of a stage `K` of the stacking: the positions `τ` of its edges of mixed colour on the parabola and
the map `Φ` of its level set onto the hull of the corners. -/
structure DiskInv (X : Config n 3) (c : Fin n → Bool) (K : Finset (Finset (Fin n)))
    (τ : Finset (Fin n) → ℝ) (Φ : (Fin 3 → ℝ) → Pl) : Prop where
  tau_inj : Set.InjOn τ (mixedEdges K c)
  three : ∃ e₁ ∈ mixedEdges K c, ∃ e₂ ∈ mixedEdges K c, ∃ e₃ ∈ mixedEdges K c,
    e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃
  cont : ContinuousOn Φ (levelDisk X K c)
  inj : Set.InjOn Φ (levelDisk X K c)
  range : Φ '' levelDisk X K c = convexHull ℝ (parab '' (τ '' mixedEdges K c))
  side1 : ∀ F ∈ boundaryFaces K, ∀ e ∈ mixedEdges K c, ∀ e' ∈ mixedEdges K c, e ⊆ F → e' ⊆ F → e ≠ e' →
    IsSide (τ '' mixedEdges K c) (τ e) (τ e') ∨ IsSide (τ '' mixedEdges K c) (τ e') (τ e)
  side2 : ∀ e ∈ mixedEdges K c, ∀ e' ∈ mixedEdges K c,
    IsSide (τ '' mixedEdges K c) (τ e) (τ e') → e ∪ e' ∈ boundaryFaces K
  aff : ∀ F ∈ boundaryFaces K, ∀ e ∈ mixedEdges K c, ∀ e' ∈ mixedEdges K c, e ⊆ F → e' ⊆ F → e ≠ e' →
    AffPair X Φ τ e e'

/-- A hull facet has exactly two edges of mixed colour (for any stage). -/
theorem boundaryFace_mixed_ncard_gen {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : TetStack S K) {c : Fin n → Bool}
    (hc : Balanced K c) {F : Finset (Fin n)} (hF : F ∈ boundaryFaces K) :
    {e | e ∈ mixedEdges K c ∧ e ⊆ F}.ncard = 2 := by
  classical
  obtain ⟨hFc, T, ⟨hTK, hFT⟩, _⟩ := hF
  have hbound (col : Bool) : (F.filter fun a => c a = col).card ≤ 2 := by
    calc _ ≤ (T.filter fun a => c a = col).card :=
           Finset.card_le_card (Finset.filter_subset_filter _ hFT)
         _ = 2 := hc.filter_card h col hTK
  have he : {e | e ∈ mixedEdges K c ∧ e ⊆ F} =
      ↑(F.powerset.filter fun e => e.card = 2 ∧ ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) := by
    ext e
    simp only [mixedEdges, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · exact fun ⟨⟨hec, _, hm⟩, heF⟩ => ⟨heF, hec, hm⟩
    · exact fun ⟨heF, hec, hm⟩ => ⟨⟨hec, ⟨T, hTK, heF.trans hFT⟩, hm⟩, heF⟩
  rw [he, Set.ncard_coe_finset]
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hFc
  have hs : ({d} : Finset (Fin n)).powerset = {∅, {d}} := by
    ext e
    simp [Finset.subset_singleton_iff]
  have ht := hbound true
  have hf := hbound false
  cases hca : c a <;> cases hcb : c b <;> cases hcd : c d <;>
    simp [Finset.powerset_insert, hs, Finset.filter_insert, Finset.filter_singleton, hca, hcb, hcd,
      hab, had, hbd] at ht hf ⊢
  all_goals
    apply Finset.card_pair
    intro heq
    have hm1 := Finset.ext_iff.mp heq a
    have hm2 := Finset.ext_iff.mp heq b
    simp [hab, had, hbd, Ne.symm hab] at hm1 hm2


/-- The hull facets after stacking `p` on the facet `F = {u, a, b}`. -/
lemma disk_boundary_stack {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p u a b : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    (hFF : F = {u, a, b}) (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b) :
    boundaryFaces (insert (insert p F) K) =
      insert {p, u, a} (insert {p, a, b} (insert {p, u, b} (boundaryFaces K \ {F}))) := by
  classical
  symm
  ext G
  rw [disk_boundary_iff, colourBoundary_stack h hp hF hu, hFF, disk_new_faces hua hub hab]
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_union,
    Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, mem_colourBoundary]
  change G = {p, u, a} ∨ G = {p, a, b} ∨ G = {p, u, b} ∨ (G ∈ boundaryFaces K ∧ G ≠ {u, a, b}) ↔
    (G ≠ {u, a, b} ∧ G ∈ boundaryFaces K) ∨ G = {p, u, a} ∨ G = {p, u, b} ∨ G = {p, a, b}
  simp only [or_comm, or_left_comm, or_assoc, and_comm]

lemma pair_members {α : Type*} {P : Set α} {X Y : α} (hP : P = {X, Y}) {A C : α} (hA : A ∈ P) (hC : C ∈ P)
    (hAC : A ≠ C) : ∀ e ∈ P, e = A ∨ e = C := by
  subst hP
  intro e he
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hC he
  rcases he with rfl | rfl <;> rcases hA with rfl | rfl <;> rcases hC with rfl | rfl <;> simp_all

end Laminar
