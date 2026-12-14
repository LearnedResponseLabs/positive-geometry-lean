/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PosSecEdges

noncomputable section
namespace Laminar

lemma posSec_consecutive_boundary (m : ℕ) (r : Fin (2 * m + 4)) :
    posSecEdges m r ∪ posSecEdges m (finRotate (2 * m + 4) r) ∈ boundaryFaces (positiveTiles m) := by
  have hrot := coe_finRotate r
  simp only [Fin.ext_iff, Fin.val_last] at hrot
  change (finRotate (2 * m + 4) r).val = (if r.val = 2 * m + 3 then 0 else r.val + 1) at hrot
  have hr := r.isLt
  have hs := (finRotate (2 * m + 4) r).isLt
  by_cases h1 : r.val ≤ m
  · have he : posSecEdges m r ∪ posSecEdges m (finRotate (2 * m + 4) r) =
        {0, posSecPage m r.val, posSecPage m (r.val + 1)} := by
      ext x
      rw [Finset.mem_union, posSec_edges_mem hr, posSec_edges_mem hs]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero,
        posSecPage_val (by omega : r.val < m + 2), posSecPage_val (by omega : r.val + 1 < m + 2)]
      split_ifs at hrot <;> omega
    rw [he]
    exact posSec_side_boundary 0 (Or.inl rfl) r.val h1
  by_cases h2 : r.val = m + 1
  · have he : posSecEdges m r ∪ posSecEdges m (finRotate (2 * m + 4) r) =
        {0, Fin.last (m + 3), posSecPage m (m + 1)} := by
      ext x
      rw [Finset.mem_union, posSec_edges_mem hr, posSec_edges_mem hs]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_last,
        posSecPage_val (by omega : m + 1 < m + 2)]
      split_ifs at hrot <;> omega
    rw [he]
    exact posSec_end_boundary (m + 1) (Or.inr rfl)
  by_cases h3 : r.val < 2 * m + 3
  · have he : posSecEdges m r ∪ posSecEdges m (finRotate (2 * m + 4) r) =
        {Fin.last (m + 3), posSecPage m (2 * m + 2 - r.val),
          posSecPage m (2 * m + 2 - r.val + 1)} := by
      ext x
      rw [Finset.mem_union, posSec_edges_mem hr, posSec_edges_mem hs]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_last,
        posSecPage_val (by omega : 2 * m + 2 - r.val < m + 2),
        posSecPage_val (by omega : 2 * m + 2 - r.val + 1 < m + 2)]
      split_ifs at hrot <;> omega
    rw [he]
    exact posSec_side_boundary (Fin.last (m + 3)) (Or.inr rfl) _ (by omega)
  · have he : posSecEdges m r ∪ posSecEdges m (finRotate (2 * m + 4) r) =
        {0, Fin.last (m + 3), posSecPage m 0} := by
      ext x
      rw [Finset.mem_union, posSec_edges_mem hr, posSec_edges_mem hs]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_last,
        posSecPage_val (by omega : 0 < m + 2)]
      split_ifs at hrot <;> omega
    rw [he]
    exact posSec_end_boundary 0 (Or.inl rfl)

theorem positive_section_corners {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X)
    {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hs : StrictlySeparates X h (spineCol m)) :
    Set.range (fun r : Fin (2 * m + 4) => posCorner X h r) = sectionCorners X (positiveTiles m) (spineCol m) h ∧
      ∀ P : Fin 3 → ℝ, h P ≠ 0 → ∀ i j l i' j' l' : ℕ, i < j → j < l → l < 2 * m + 4 → i' < j' → j' < l' →
        l' < 2 * m + 4 →
        0 < det4 (posCorner X h i) (posCorner X h j) (posCorner X h l) P *
          det4 (posCorner X h i') (posCorner X h j') (posCorner X h l') P := by
  constructor
  · ext q
    constructor
    · rintro ⟨r, rfl⟩
      have hb := posSec_edge_bounds r.isLt
      have hc := posSec_edge_colours r.isLt
      exact ⟨(posCornerEdge m r).1, (posCornerEdge m r).2, hc.1, hc.2,
        posSec_mixed_pair _ _ hb.1 hb.2.1 hb.2.2, rfl⟩
    · rintro ⟨a, b, ha, hb, -, rfl⟩
      obtain ⟨r, hr⟩ := posSec_mixed_index a b ha hb
      refine ⟨r, ?_⟩
      simp only [posCorner, hr]
  · intro P hP i j l i' j' l' hij hjl hl hij' hjl' hl'
    have hD := posSec_data X hpos
    have hb : Balanced (positiveTiles m) (spineCol m) := by
      rw [posSec_bookTiles]
      exact hD.balanced_spine
    have hn : 2 * (m + 4) - 4 = 2 * m + 4 := by omega
    have H := section_boundary_minors X hD.gp (positive_stacking X hpos) hb hs
    rw [hn] at H
    let e : Fin (2 * m + 4) → Finset (Fin (m + 4)) := fun r => posSecEdges m r
    have he : Function.Injective e := by
      intro r s hrs
      exact Fin.ext (posSec_edges_injective r.isLt s.isLt hrs)
    have hm : ∀ r, e r ∈ mixedEdges (positiveTiles m) (spineCol m) :=
      fun r => posSec_edge_mixed r.isLt
    have hf : ∀ r, e r ∪ e (finRotate _ r) ∈ boundaryFaces (positiveTiles m) :=
      posSec_consecutive_boundary m
    let q : Fin (2 * m + 4) → Fin 3 → ℝ := fun r => posCorner X h r
    have hq : ∀ r, ∃ a ∈ e r, ∃ b ∈ e r, a ≠ b ∧ q r = crossPt h (X a) (X b) := by
      intro r
      have hc := posSec_edge_colours r.isLt
      refine ⟨(posCornerEdge m r).1, by simp [e, posSecEdges],
        (posCornerEdge m r).2, by simp [e, posSecEdges], ?_, rfl⟩
      intro heq
      have heq := congrArg (spineCol m) heq
      simp [hc.1, hc.2] at heq
    exact H e he hm hf q hq P hP ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨l, hl⟩
      ⟨i', by omega⟩ ⟨j', by omega⟩ ⟨l', hl'⟩ hij hjl hij' hjl'

end Laminar
