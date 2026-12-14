/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallInv

/-! # Laminar, layer 6 (batch 3): the first stage, one tile

The four edges of mixed colour of a tile `{p, u, a, b}` go to the parameters `0, 1, 2, 3` of the parabola, in the order
`ua, pa, pb, ub`, and the tile goes to its model quadrilateral. -/

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- A balanced tile has the four roles. -/
lemma balanced_tile_roles {c : Fin n → Bool} {T : Finset (Fin n)} (hT : T.card = 4) (hc : Balanced {T} c) :
    ∃ p u a b, Roles c p u a b ∧ T = roleTile p u a b := by
  classical
  have ht : (T.filter fun a => c a = true).card = 2 := hc T (by simp)
  have hf : (T.filter fun a => c a = false).card = 2 :=
    hc.filter_card (TetStack.tile hT) false (Finset.mem_singleton_self T)
  obtain ⟨u, p, hup, hpos⟩ := Finset.card_eq_two.mp ht
  obtain ⟨a, b, hab, hneg⟩ := Finset.card_eq_two.mp hf
  have hu : u ∈ T.filter fun a => c a = true := by rw [hpos]; simp
  have hp : p ∈ T.filter fun a => c a = true := by rw [hpos]; simp
  have ha : a ∈ T.filter fun a => c a = false := by rw [hneg]; simp
  have hb : b ∈ T.filter fun a => c a = false := by rw [hneg]; simp
  rw [Finset.mem_filter] at hu hp ha hb
  have hpart : T.filter (fun a => c a = true) ∪ T.filter (fun a => c a = false) = T := by
    ext x; cases hcx : c x <;> simp [hcx]
  refine ⟨p, u, a, b, ⟨?_, ?_, ?_, ?_, ?_, hab, ?_, ?_, ?_⟩, ?_⟩
  · exact fun h => hup h.symm
  · intro h; have := hp.2; rw [h, ha.2] at this; exact absurd this (by simp)
  · intro h; have := hp.2; rw [h, hb.2] at this; exact absurd this (by simp)
  · intro h; have := hu.2; rw [h, ha.2] at this; exact absurd this (by simp)
  · intro h; have := hu.2; rw [h, hb.2] at this; exact absurd this (by simp)
  · rw [hp.2, hu.2]
  · rw [ha.2, hb.2]
  · rw [hu.2, ha.2]; simp
  · rw [← hpart, hpos, hneg]
    ext x; simp [roleTile, or_comm, or_left_comm, or_assoc]

section
variable {c : Fin n → Bool} {p u a b : Fin n}

/-- The four edges of mixed colour of a tile. -/
lemma Roles.mixed_single (h : Roles c p u a b) :
    mixedEdges {roleTile p u a b} c = {{u, a}, {p, a}, {p, b}, {u, b}} := by
  have hcpa : c p ≠ c a := by rw [h.cpu]; exact h.cua
  have hcpb : c p ≠ c b := by rw [h.cpu, ← h.cab]; exact h.cua
  have hcub : c u ≠ c b := by rw [← h.cab]; exact h.cua
  have hmem : ∀ {x y : Fin n}, x ∈ roleTile p u a b → y ∈ roleTile p u a b → x ≠ y → c x ≠ c y →
      ({x, y} : Finset (Fin n)) ∈ mixedEdges {roleTile p u a b} c := fun hx hy hxy hc =>
    disk_mixed_pair.mpr ⟨hxy, ⟨_, Finset.mem_singleton_self _, hx, hy⟩, hc⟩
  ext e
  constructor
  · intro he
    obtain ⟨x, y, rfl, hx, hy, T', hT', hxT, hyT⟩ := disk_mixed_pair_exists he
    rw [Finset.mem_singleton] at hT'
    rw [hT'] at hxT hyT
    have cx := (h.mem_iff).mp hxT
    have cy := (h.mem_iff).mp hyT
    have hcpu := h.cpu
    have hcab := h.cab
    have hcua := h.cua
    cases hcu : c u <;> cases hca : c a <;>
    rcases cx with h1 | h1 | h1 | h1 <;> rcases cy with h2 | h2 | h2 | h2 <;>
      rw [h1] at hx <;> rw [h2] at hy <;> rw [h1, h2] <;>
      first
      | (exfalso; simp_all; done)
      | simp [Finset.pair_comm]
  · intro he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hmem (by simp [roleTile]) (by simp [roleTile]) h.ua h.cua
    · exact hmem (by simp [roleTile]) (by simp [roleTile]) h.pa hcpa
    · exact hmem (by simp [roleTile]) (by simp [roleTile]) h.pb hcpb
    · exact hmem (by simp [roleTile]) (by simp [roleTile]) h.ub hcub

end

/-- The model positions `0, 1, 2, 3` of the first stage form a convex polygon. -/
lemma sideV_basic : IsSide ({0, 3} : Set ℝ) 0 3 := by
  refine ⟨by simp, by simp, by norm_num, ?_⟩
  intro x hx h1 h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> contradiction

lemma hull_base_eq :
    convexHull ℝ (parab '' (insert 2 (insert 1 {0, 3}) : Set ℝ)) =
      convexHull ℝ {parab 0, parab 1, parab 3} ∪ convexHull ℝ {parab 1, parab 2, parab 3} := by
  have h0 := sideV_basic
  have hs1 : omg 0 3 1 < 0 := by norm_num [omg]
  obtain ⟨l1, l2⟩ := h0.insert_left hs1
  have e1 := hull_insert_eq (V := ({0, 3} : Set ℝ)) (by simp) (by simp) h0.left_nonneg hs1 l1 l2
  have h1 : IsSide (insert 1 ({0, 3} : Set ℝ)) 1 3 := h0.split_right hs1
  have hs2 : omg 1 3 2 < 0 := by norm_num [omg]
  obtain ⟨m1, m2⟩ := h1.insert_left hs2
  have e2 := hull_insert_eq (V := insert 1 ({0, 3} : Set ℝ)) (A := 1) (B := 3) (s := 2) (by simp) (by simp)
    h1.left_nonneg hs2 m1 m2
  rw [e2, e1]
  have hsub : convexHull ℝ (parab '' ({0, 3} : Set ℝ)) ⊆ convexHull ℝ {parab 0, parab 1, parab 3} := by
    apply convexHull_mono
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl <;> simp
  rw [Set.union_eq_right.mpr hsub]

lemma sideV_cases {s t : ℝ} (hs : s ∈ (insert 2 (insert 1 {0, 3}) : Set ℝ))
    (ht : t ∈ (insert 2 (insert 1 {0, 3}) : Set ℝ)) (h : IsSide (insert 2 (insert 1 {0, 3}) : Set ℝ) s t) :
    (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 2) ∨ (s = 2 ∧ t = 3) ∨ (s = 3 ∧ t = 0) := by
  have key : ∀ x ∈ (insert 2 (insert 1 {0, 3}) : Set ℝ), x = s ∨ x = t ∨ 0 < omg s t x := by
    intro x hx
    by_cases h1 : x = s
    · exact Or.inl h1
    by_cases h2 : x = t
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (h.2.2.2 x hx h1 h2))
  have k0 := key 0 (by simp)
  have k1 := key 1 (by simp)
  have k2 := key 2 (by simp)
  have k3 := key 3 (by simp)
  have hst := h.2.2.1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;>
    first | (exfalso; exact hst rfl) | (norm_num [omg] at k0 k1 k2 k3 ⊢; done) | (norm_num [omg] at *; done)

lemma sideV_01 : IsSide (insert 2 (insert 1 {0, 3}) : Set ℝ) 0 1 := by
  refine ⟨by simp, by simp, by norm_num, ?_⟩
  intro x hx h1 h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> first | (exfalso; simp_all; done) | norm_num [omg]

lemma sideV_12 : IsSide (insert 2 (insert 1 {0, 3}) : Set ℝ) 1 2 := by
  refine ⟨by simp, by simp, by norm_num, ?_⟩
  intro x hx h1 h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> first | (exfalso; simp_all; done) | norm_num [omg]

lemma sideV_23 : IsSide (insert 2 (insert 1 {0, 3}) : Set ℝ) 2 3 := by
  refine ⟨by simp, by simp, by norm_num, ?_⟩
  intro x hx h1 h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> first | (exfalso; simp_all; done) | norm_num [omg]

lemma sideV_30 : IsSide (insert 2 (insert 1 {0, 3}) : Set ℝ) 3 0 := by
  refine ⟨by simp, by simp, by norm_num, ?_⟩
  intro x hx h1 h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> first | (exfalso; simp_all; done) | norm_num [omg]

section
variable {c : Fin n → Bool} {p u a b : Fin n}

/-- The model positions of the four edges of a tile. -/
def tau0 (p u a b : Fin n) (e : Finset (Fin n)) : ℝ :=
  if e = {u, a} then 0 else if e = {p, a} then 1 else if e = {p, b} then 2 else 3

lemma Roles.edges_ne (h : Roles c p u a b) :
    ({u, a} : Finset (Fin n)) ≠ {p, a} ∧ ({u, a} : Finset (Fin n)) ≠ {p, b} ∧
    ({u, a} : Finset (Fin n)) ≠ {u, b} ∧ ({p, a} : Finset (Fin n)) ≠ {p, b} ∧
    ({p, a} : Finset (Fin n)) ≠ {u, b} ∧ ({p, b} : Finset (Fin n)) ≠ {u, b} := by
  simp [disk_pair_eq, h.pu, h.pu.symm, h.pa, h.pa.symm, h.pb, h.pb.symm, h.ua, h.ua.symm, h.ub, h.ub.symm,
    h.ab, h.ab.symm]

lemma Roles.tau0_vals (h : Roles c p u a b) :
    tau0 p u a b {u, a} = 0 ∧ tau0 p u a b {p, a} = 1 ∧ tau0 p u a b {p, b} = 2 ∧
      tau0 p u a b {u, b} = 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.edges_ne
  simp [tau0, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]

lemma Roles.quad : Quad4 0 3 1 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [omg]

/-- A pair of edges of mixed colour of a tile inside a face (three labels) share a label. -/
lemma Roles.pairs_in_face (h : Roles c p u a b) {F : Finset (Fin n)} (hF : F.card = 3)
    {e e' : Finset (Fin n)}
    (he : e ∈ ({{u, a}, {p, a}, {p, b}, {u, b}} : Set (Finset (Fin n))))
    (he' : e' ∈ ({{u, a}, {p, a}, {p, b}, {u, b}} : Set (Finset (Fin n)))) (hF1 : e ⊆ F) (hF2 : e' ⊆ F)
    (hne : e ≠ e') :
    (e = {u, a} ∧ e' = {p, a}) ∨ (e = {p, a} ∧ e' = {u, a}) ∨ (e = {u, a} ∧ e' = {u, b}) ∨
    (e = {u, b} ∧ e' = {u, a}) ∨ (e = {p, a} ∧ e' = {p, b}) ∨ (e = {p, b} ∧ e' = {p, a}) ∨
    (e = {p, b} ∧ e' = {u, b}) ∨ (e = {u, b} ∧ e' = {p, b}) := by
  have h4 : roleTile p u a b ⊆ F → False := by
    intro hs
    have := Finset.card_le_card hs
    rw [h.card] at this; omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
  rcases he with rfl | rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; exact hne rfl)
    | (simp; done)
    | (exfalso; apply h4
       intro x hx
       simp only [roleTile, Finset.mem_insert, Finset.mem_singleton] at hx
       have h1 := hF1
       have h2 := hF2
       simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h1 h2
       rcases hx with rfl | rfl | rfl | rfl <;> tauto)

lemma Roles.face_mem (h : Roles c p u a b) {F : Finset (Fin n)} (hF : F ⊆ roleTile p u a b) (hc : F.card = 3) :
    F ∈ boundaryFaces {roleTile p u a b} := by
  rw [disk_boundary_singleton]
  exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨hF, hc⟩)

lemma Roles.faces (h : Roles c p u a b) :
    ({p, u, a} : Finset (Fin n)) ∈ boundaryFaces {roleTile p u a b} ∧
    ({p, a, b} : Finset (Fin n)) ∈ boundaryFaces {roleTile p u a b} ∧
    ({p, u, b} : Finset (Fin n)) ∈ boundaryFaces {roleTile p u a b} ∧
    ({u, a, b} : Finset (Fin n)) ∈ boundaryFaces {roleTile p u a b} := by
  refine ⟨h.face_mem ?_ ?_, h.face_mem ?_ ?_, h.face_mem ?_ ?_, h.face_mem ?_ ?_⟩
  all_goals first
    | (intro x hx; simp only [roleTile, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
    | (rw [Finset.card_eq_three]; first
        | exact ⟨p, u, a, h.pu, h.pa, h.ua, rfl⟩ | exact ⟨p, a, b, h.pa, h.pb, h.ab, rfl⟩
        | exact ⟨p, u, b, h.pu, h.pb, h.ub, rfl⟩ | exact ⟨u, a, b, h.ua, h.ub, h.ab, rfl⟩)

end

section
variable {c : Fin n → Bool} {p u a b : Fin n}

lemma Roles.base_hV (h : Roles c p u a b) :
    tau0 p u a b '' mixedEdges {roleTile p u a b} c = (insert 2 (insert 1 {0, 3}) : Set ℝ) := by
  obtain ⟨v1, v2, v3, v4⟩ := h.tau0_vals
  rw [h.mixed_single]
  ext x
  simp only [Set.image_insert_eq, Set.image_singleton, v1, v2, v3, v4, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

lemma Roles.base_inj (h : Roles c p u a b) : Set.InjOn (tau0 p u a b) (mixedEdges {roleTile p u a b} c) := by
  obtain ⟨v1, v2, v3, v4⟩ := h.tau0_vals
  obtain ⟨hAC, hAD, hAB, hCD, hCB, hDB⟩ := h.edges_ne
  rw [h.mixed_single]
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> simp_all

lemma Roles.base_side1 (h : Roles c p u a b) :
    ∀ F ∈ boundaryFaces {roleTile p u a b}, ∀ e ∈ mixedEdges {roleTile p u a b} c,
      ∀ e' ∈ mixedEdges {roleTile p u a b} c, e ⊆ F → e' ⊆ F → e ≠ e' →
      IsSide (tau0 p u a b '' mixedEdges {roleTile p u a b} c) (tau0 p u a b e) (tau0 p u a b e') ∨
      IsSide (tau0 p u a b '' mixedEdges {roleTile p u a b} c) (tau0 p u a b e') (tau0 p u a b e) := by
  obtain ⟨v1, v2, v3, v4⟩ := h.tau0_vals
  intro F hF e he e' he' hF1 hF2 hne
  rw [h.mixed_single] at he he'
  rw [h.base_hV]
  rcases h.pairs_in_face hF.1 he he' hF1 hF2 hne with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [v1, v2, v3, v4]
  · exact Or.inl sideV_01
  · exact Or.inr sideV_01
  · exact Or.inr sideV_30
  · exact Or.inl sideV_30
  · exact Or.inl sideV_12
  · exact Or.inr sideV_12
  · exact Or.inl sideV_23
  · exact Or.inr sideV_23

lemma union_aux1 (p u a : Fin n) : ({u, a} : Finset (Fin n)) ∪ {p, a} = {p, u, a} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

lemma union_aux2 (p a b : Fin n) : ({p, a} : Finset (Fin n)) ∪ {p, b} = {p, a, b} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

lemma union_aux3 (p u b : Fin n) : ({p, b} : Finset (Fin n)) ∪ {u, b} = {p, u, b} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

lemma union_aux4 (u a b : Fin n) : ({u, b} : Finset (Fin n)) ∪ {u, a} = {u, a, b} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

lemma Roles.base_side2 (h : Roles c p u a b) :
    ∀ e ∈ mixedEdges {roleTile p u a b} c, ∀ e' ∈ mixedEdges {roleTile p u a b} c,
      IsSide (tau0 p u a b '' mixedEdges {roleTile p u a b} c) (tau0 p u a b e) (tau0 p u a b e') →
      e ∪ e' ∈ boundaryFaces {roleTile p u a b} := by
  obtain ⟨v1, v2, v3, v4⟩ := h.tau0_vals
  obtain ⟨hf1, hf2, hf3, hf4⟩ := h.faces
  intro e he e' he' hs
  rw [h.mixed_single] at he he'
  rw [h.base_hV] at hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
  have hU1 : ({u, a} : Finset (Fin n)) ∪ {p, a} ∈ boundaryFaces {roleTile p u a b} := by
    rw [union_aux1]; exact hf1
  have hU2 : ({p, a} : Finset (Fin n)) ∪ {p, b} ∈ boundaryFaces {roleTile p u a b} := by
    rw [union_aux2]; exact hf2
  have hU3 : ({p, b} : Finset (Fin n)) ∪ {u, b} ∈ boundaryFaces {roleTile p u a b} := by
    rw [union_aux3]; exact hf3
  have hU4 : ({u, b} : Finset (Fin n)) ∪ {u, a} ∈ boundaryFaces {roleTile p u a b} := by
    rw [union_aux4]; exact hf4
  rcases he with rfl | rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl | rfl <;>
    simp only [v1, v2, v3, v4] at hs <;>
    first
    | (exfalso; exact hs.2.2.1 rfl)
    | (have hh := sideV_cases (by simp) (by simp) hs; norm_num at hh; done)
    | exact hU1 | exact hU2 | exact hU3 | exact hU4

lemma Roles.base_aff (X : Config n 3) (hgp : GeneralPosition X) (h : Roles c p u a b) :
    ∀ F ∈ boundaryFaces {roleTile p u a b}, ∀ e ∈ mixedEdges {roleTile p u a b} c,
      ∀ e' ∈ mixedEdges {roleTile p u a b} c, e ⊆ F → e' ⊆ F → e ≠ e' →
      AffPair X (Psi X hgp h 0 3 1 2) (tau0 p u a b) e e' := by
  obtain ⟨v1, v2, v3, v4⟩ := h.tau0_vals
  intro F hF e he e' he' hF1 hF2 hne
  rw [h.mixed_single] at he he'
  have hAC : AffPair X (Psi X hgp h 0 3 1 2) (tau0 p u a b) {u, a} {p, a} := by
    intro θ h0 h1
    rw [emidE_pair X h.ua, emidE_pair X h.pa, v1, v2]
    exact h.Psi_side_AC X hgp 0 3 1 2 θ h0 h1
  have hAB : AffPair X (Psi X hgp h 0 3 1 2) (tau0 p u a b) {u, a} {u, b} := by
    intro θ h0 h1
    rw [emidE_pair X h.ua, emidE_pair X h.ub, v1, v4]
    exact h.Psi_side_AB X hgp 0 3 1 2 θ h0 h1
  have hCD : AffPair X (Psi X hgp h 0 3 1 2) (tau0 p u a b) {p, a} {p, b} := by
    intro θ h0 h1
    rw [emidE_pair X h.pa, emidE_pair X h.pb, v2, v3]
    exact h.Psi_side_CD X hgp 0 3 1 2 θ h0 h1
  have hDB : AffPair X (Psi X hgp h 0 3 1 2) (tau0 p u a b) {p, b} {u, b} := by
    intro θ h0 h1
    rw [emidE_pair X h.pb, emidE_pair X h.ub, v3, v4]
    exact h.Psi_side_DB X hgp 0 3 1 2 θ h0 h1
  rcases h.pairs_in_face hF.1 he he' hF1 hF2 hne with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hAC
  · exact hAC.symm
  · exact hAB
  · exact hAB.symm
  · exact hCD
  · exact hCD.symm
  · exact hDB
  · exact hDB.symm

/-- **The first stage.** -/
theorem disk_inv_roles (X : Config n 3) (hgp : GeneralPosition X) (h : Roles c p u a b) :
    ∃ τ Φ, DiskInv X c {roleTile p u a b} τ Φ := by
  obtain ⟨v1, v2, v3, v4⟩ := h.tau0_vals
  obtain ⟨hAC, hAD, hAB, hCD, hCB, hDB⟩ := h.edges_ne
  have hq : Quad4 0 3 1 2 := Roles.quad
  have hE := h.mixed_single
  have hL : levelDisk X {roleTile p u a b} c = tileLevel X (roleTile p u a b) c := by simp [levelDisk]
  refine ⟨tau0 p u a b, Psi X hgp h 0 3 1 2, ?_⟩
  refine ⟨h.base_inj, ?_, ?_, ?_, ?_, h.base_side1, h.base_side2, h.base_aff X hgp⟩
  · refine ⟨{u, a}, by rw [hE]; simp, {p, a}, by rw [hE]; simp, {p, b}, by rw [hE]; simp, hAC, hAD, hCD⟩
  · rw [hL]; exact (Psi_continuous X hgp h 0 3 1 2).continuousOn
  · rw [hL]; exact Psi_injOn X hgp h hq
  · rw [hL, Psi_image X hgp h hq, h.base_hV, hull_base_eq]

end

end Laminar
