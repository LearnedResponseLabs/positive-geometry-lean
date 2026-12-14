/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PosSecBook
import Laminar.DiskOrder

noncomputable section
namespace Laminar

def posSecEdges (m r : ℕ) : Finset (Fin (m + 4)) :=
  {(posCornerEdge m r).1, (posCornerEdge m r).2}

lemma posSec_edge_values {m r : ℕ} (hr : r < 2 * m + 4) :
    (posCornerEdge m r).1.val = (if r ≤ m + 1 then 0 else m + 3) ∧
    (posCornerEdge m r).2.val = (if r ≤ m + 1 then r + 1 else 2 * m + 4 - r) := by
  unfold posCornerEdge
  split_ifs with h <;> simp only [Prod.fst, Prod.snd, Fin.val_zero, Fin.val_last] <;>
    constructor <;> first | trivial | omega

lemma posSec_edge_bounds {m r : ℕ} (hr : r < 2 * m + 4) :
    ((posCornerEdge m r).1 = 0 ∨ (posCornerEdge m r).1 = Fin.last (m + 3)) ∧
      0 < (posCornerEdge m r).2.val ∧ (posCornerEdge m r).2.val < m + 3 := by
  have hv := posSec_edge_values hr
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
  split_ifs at hv <;> omega

lemma posSec_edge_colours {m r : ℕ} (hr : r < 2 * m + 4) :
    spineCol m (posCornerEdge m r).1 = true ∧ spineCol m (posCornerEdge m r).2 = false := by
  have hb := posSec_edge_bounds hr
  constructor
  · simpa [spineCol] using hb.1
  · apply decide_eq_false_iff_not.mpr
    rintro (he | he)
    · have hv : (posCornerEdge m r).2.val = 0 := congrArg Fin.val he
      omega
    · have hv : (posCornerEdge m r).2.val = m + 3 := congrArg Fin.val he
      omega

lemma posSec_mixed_pair {m : ℕ} (a b : Fin (m + 4))
    (ha : a = 0 ∨ a = Fin.last (m + 3)) (hb0 : 0 < b.val) (hb1 : b.val < m + 3) :
    ∃ T ∈ positiveTiles m, a ∈ T ∧ b ∈ T := by
  let j : Fin (m + 1) := ⟨min (b.val - 1) m, by omega⟩
  refine ⟨_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
  · rcases ha with rfl | rfl <;> simp
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    dsimp [j]
    omega

lemma posSec_edge_mixed {m r : ℕ} (hr : r < 2 * m + 4) :
    posSecEdges m r ∈ mixedEdges (positiveTiles m) (spineCol m) := by
  have hb := posSec_edge_bounds hr
  have hc := posSec_edge_colours hr
  have hne : (posCornerEdge m r).1 ≠ (posCornerEdge m r).2 := by
    intro he
    have := congrArg (spineCol m) he
    simp [hc.1, hc.2] at this
  obtain ⟨T, hT, haT, hbT⟩ := posSec_mixed_pair _ _ hb.1 hb.2.1 hb.2.2
  refine ⟨?_, ⟨T, hT, ?_⟩, (posCornerEdge m r).1, by simp [posSecEdges],
    (posCornerEdge m r).2, by simp [posSecEdges], ?_⟩
  · simp [posSecEdges, hne]
  · exact Finset.insert_subset_iff.mpr ⟨haT, Finset.singleton_subset_iff.mpr hbT⟩
  · simp [hc.1, hc.2]

lemma posSec_edges_mem {m r : ℕ} (hr : r < 2 * m + 4) (x : Fin (m + 4)) :
    x ∈ posSecEdges m r ↔
      (r ≤ m + 1 ∧ (x.val = 0 ∨ x.val = r + 1)) ∨
      (m + 1 < r ∧ (x.val = m + 3 ∨ x.val = 2 * m + 4 - r)) := by
  have hv := posSec_edge_values hr
  simp only [posSecEdges, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hv.1, hv.2]
  split_ifs <;> omega

lemma posSec_edges_injective {m r s : ℕ} (hr : r < 2 * m + 4) (hs : s < 2 * m + 4)
    (he : posSecEdges m r = posSecEdges m s) : r = s := by
  have hf : (posCornerEdge m r).1 ∈ posSecEdges m s := by rw [← he]; simp [posSecEdges]
  have hg : (posCornerEdge m r).2 ∈ posSecEdges m s := by rw [← he]; simp [posSecEdges]
  rw [posSec_edges_mem hs] at hf hg
  have hv := posSec_edge_values hr
  split_ifs at hv <;> omega

lemma posSec_mixed_index {m : ℕ} (a b : Fin (m + 4))
    (ha : spineCol m a = true) (hb : spineCol m b = false) :
    ∃ r : Fin (2 * m + 4), posCornerEdge m r = (a, b) := by
  have ha : a = 0 ∨ a = Fin.last (m + 3) := by simpa [spineCol] using ha
  have hb : b.val ≠ 0 ∧ b.val ≠ m + 3 := by
    have hn : ¬ (b = 0 ∨ b = Fin.last (m + 3)) := of_decide_eq_false hb
    simpa only [not_or, Fin.ext_iff, Fin.val_zero, Fin.val_last] using hn
  have hb0 : 0 < b.val := by omega
  have hb1 : b.val < m + 3 := by omega
  rcases ha with rfl | rfl
  · refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
    have hv := posSec_edge_values (m := m) (r := b.val - 1) (by omega)
    apply Prod.ext <;> apply Fin.ext <;> simp only [Prod.fst, Prod.snd, Fin.val_zero]
    · rw [hv.1, if_pos (by omega)]
    · rw [hv.2, if_pos (by omega)]
      omega
  · refine ⟨⟨2 * m + 4 - b.val, by omega⟩, ?_⟩
    have hv := posSec_edge_values (m := m) (r := 2 * m + 4 - b.val) (by omega)
    apply Prod.ext <;> apply Fin.ext <;> simp only [Prod.fst, Prod.snd, Fin.val_last]
    · rw [hv.1, if_neg (by omega)]
    · rw [hv.2, if_neg (by omega)]
      omega

lemma posSec_side_boundary {m : ℕ} (e : Fin (m + 4)) (he : e = 0 ∨ e = Fin.last (m + 3))
    (i : ℕ) (hi : i ≤ m) :
    {e, posSecPage m i, posSecPage m (i + 1)} ∈ boundaryFaces (positiveTiles m) := by
  have hi0 := posSecPage_val (m := m) (i := i) (by omega)
  have hi1 := posSecPage_val (m := m) (i := i + 1) (by omega)
  have hev : e.val = 0 ∨ e.val = m + 3 := by
    simpa only [Fin.ext_iff, Fin.val_zero, Fin.val_last] using he
  have h1 : e ≠ posSecPage m i := by intro h; have := congrArg Fin.val h; omega
  have h2 : e ≠ posSecPage m (i + 1) := by intro h; have := congrArg Fin.val h; omega
  have h3 : posSecPage m i ≠ posSecPage m (i + 1) := by intro h; have := congrArg Fin.val h; omega
  refine ⟨by simp [h1, h2, h3], ?_⟩
  rw [posSec_bookTiles]
  refine ⟨{0, Fin.last (m + 3), posSecPage m i, posSecPage m (i + 1)},
    ⟨(mem_bookTiles (by omega)).mpr ⟨i, by omega, rfl⟩, ?_⟩, ?_⟩
  · rcases he with rfl | rfl <;> simp
  · rintro T ⟨hT, hsub⟩
    obtain ⟨j, hj, rfl⟩ := (mem_bookTiles (by omega)).mp hT
    have hji := hsub (show posSecPage m i ∈ {e, posSecPage m i, posSecPage m (i + 1)} by simp)
    have hjj := hsub (show posSecPage m (i + 1) ∈ {e, posSecPage m i, posSecPage m (i + 1)} by simp)
    have hj0 := posSecPage_val (m := m) (i := j) (by omega)
    have hj1 := posSecPage_val (m := m) (i := j + 1) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hji hjj
    have hij : j = i := by omega
    subst j
    rfl

lemma posSec_end_boundary {m : ℕ} (i : ℕ) (hi : i = 0 ∨ i = m + 1) :
    {0, Fin.last (m + 3), posSecPage m i} ∈ boundaryFaces (positiveTiles m) := by
  have hiv := posSecPage_val (m := m) (i := i) (by omega)
  have ha : (0 : Fin (m + 4)) ≠ Fin.last (m + 3) := by simp [Fin.ext_iff]
  have hb : (0 : Fin (m + 4)) ≠ posSecPage m i := by intro h; have := congrArg Fin.val h; simp at this; omega
  have hc : Fin.last (m + 3) ≠ posSecPage m i := by intro h; have := congrArg Fin.val h; simp at this; omega
  refine ⟨by simp [ha, hb, hc], ?_⟩
  rw [posSec_bookTiles]
  let j := min i m
  refine ⟨{0, Fin.last (m + 3), posSecPage m j, posSecPage m (j + 1)},
    ⟨(mem_bookTiles (by omega)).mpr ⟨j, by dsimp [j]; omega, rfl⟩, ?_⟩, ?_⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
      Finset.mem_singleton, true_or, true_and, or_true]
    have hj0 := posSecPage_val (m := m) (i := j) (by dsimp [j]; omega)
    have hj1 := posSecPage_val (m := m) (i := j + 1) (by dsimp [j]; omega)
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
    dsimp [j] at *
    omega
  · rintro T ⟨hT, hsub⟩
    obtain ⟨k, hk, rfl⟩ := (mem_bookTiles (by omega)).mp hT
    have hmem := hsub (show posSecPage m i ∈ {0, Fin.last (m + 3), posSecPage m i} by simp)
    have hk0 := posSecPage_val (m := m) (i := k) (by omega)
    have hk1 := posSecPage_val (m := m) (i := k + 1) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hmem
    have hkj : k = j := by dsimp [j]; omega
    subst k
    rfl

end Laminar
