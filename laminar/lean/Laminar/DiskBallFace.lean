/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallTile
import Laminar.DiskSurgery

/-! # Laminar, layer 6 (batch 3): the hull-facet segments and the compactness of the level set

A hull facet `{u, a, b}` of a tile, with `u` of one colour and `a, b` of the other, carries the segment joining the
midpoints of its two edges of mixed colour. The level set `levelDisk` is a finite union of compact quadrilaterals. -/

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- The midpoint of an edge, as a function of the edge. -/
def emidE (X : Config n 3) (e : Finset (Fin n)) : Fin 3 → ℝ := (1 / 2 : ℝ) • ∑ i ∈ e, X i

lemma emidE_pair (X : Config n 3) {x y : Fin n} (h : x ≠ y) : emidE X {x, y} = emid X x y := by
  simp [emidE, emid, Finset.sum_pair h]

/-- `Φ` is affine along the segment joining the midpoints of the edges `e, e'`, with the values `τ e, τ e'`
at the ends. -/
def AffPair (X : Config n 3) (Φ : (Fin 3 → ℝ) → Pl) (τ : Finset (Fin n) → ℝ) (e e' : Finset (Fin n)) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    Φ ((1 - θ) • emidE X e + θ • emidE X e') = (1 - θ) • parab (τ e) + θ • parab (τ e')

lemma AffPair.symm {X : Config n 3} {Φ : (Fin 3 → ℝ) → Pl} {τ : Finset (Fin n) → ℝ} {e e' : Finset (Fin n)}
    (h : AffPair X Φ τ e e') : AffPair X Φ τ e' e := by
  intro θ h0 h1
  have := h (1 - θ) (by linarith) (by linarith)
  rw [sub_sub_cancel] at this
  rw [add_comm, this, add_comm]

lemma tileLevel_isCompact (X : Config n 3) (T : Finset (Fin n)) (c : Fin n → Bool) :
    IsCompact (tileLevel X T c) := by
  rw [diskLevel_hull]
  apply Set.Finite.isCompact_convexHull
  have : mixedMidpoints X T c ⊆ (fun ab : Fin n × Fin n => midpoint ℝ (X ab.1) (X ab.2)) '' Set.univ := by
    rintro _ ⟨a, -, b, -, -, -, rfl⟩
    exact ⟨(a, b), Set.mem_univ _, rfl⟩
  exact (Set.finite_univ.image _).subset this

lemma levelDisk_isCompact (X : Config n 3) (K : Finset (Finset (Fin n))) (c : Fin n → Bool) :
    IsCompact (levelDisk X K c) := by
  unfold levelDisk
  exact K.finite_toSet.isCompact_biUnion fun T _ => tileLevel_isCompact X T c

lemma levelDisk_insert (X : Config n 3) (T : Finset (Fin n)) (K : Finset (Finset (Fin n))) (c : Fin n → Bool) :
    levelDisk X (insert T K) c = tileLevel X T c ∪ levelDisk X K c := by
  unfold levelDisk
  simp

lemma tileLevel_subset_levelDisk (X : Config n 3) {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hT : T ∈ K) (c : Fin n → Bool) : tileLevel X T c ⊆ levelDisk X K c := by
  intro x hx
  exact Set.mem_biUnion hT hx

/-- The segment on a hull facet `{u, a, b}` with `u` of the other colour. -/
lemma tileLevel_face (X : Config n 3) {c : Fin n → Bool} {u a b : Fin n} (hua : u ≠ a) (hub : u ≠ b)
    (hab : a ≠ b) (hcua : c u ≠ c a) (hcub : c u ≠ c b) :
    tileLevel X {u, a, b} c = segment ℝ (emid X u a) (emid X u b) := by
  rw [diskLevel_hull]
  have hcab : c a = c b := by
    cases h1 : c u <;> cases h2 : c a <;> cases h3 : c b <;> simp_all
  have hm : mixedMidpoints X {u, a, b} c = {emid X u a, emid X u b} := by
    ext q
    simp only [mixedMidpoints, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    cases hcu : c u
    · have ha : c a = true := by cases h : c a <;> simp_all
      have hb : c b = true := by rw [← hcab]; exact ha
      constructor
      · rintro ⟨x, hx, y, hy, hcx, hcy, rfl⟩
        have hyu : y = u := by rcases hy with rfl | rfl | rfl <;> simp_all
        subst hyu
        rcases hx with rfl | rfl | rfl
        · simp_all
        · left; rw [emid_eq_midpoint, midpoint_comm]
        · right; rw [emid_eq_midpoint, midpoint_comm]
      · rintro (rfl | rfl)
        · exact ⟨a, by simp, u, by simp, ha, hcu, by rw [emid_eq_midpoint, midpoint_comm]⟩
        · exact ⟨b, by simp, u, by simp, hb, hcu, by rw [emid_eq_midpoint, midpoint_comm]⟩
    · have ha : c a = false := by cases h : c a <;> simp_all
      have hb : c b = false := by rw [← hcab]; exact ha
      constructor
      · rintro ⟨x, hx, y, hy, hcx, hcy, rfl⟩
        have hxu : x = u := by rcases hx with rfl | rfl | rfl <;> simp_all
        subst hxu
        rcases hy with rfl | rfl | rfl
        · simp_all
        · left; rw [emid_eq_midpoint]
        · right; rw [emid_eq_midpoint]
      · rintro (rfl | rfl)
        · exact ⟨u, by simp, a, by simp, hcu, ha, by rw [emid_eq_midpoint]⟩
        · exact ⟨u, by simp, b, by simp, hcu, hb, by rw [emid_eq_midpoint]⟩
  rw [hm, convexHull_pair]

section Sides
variable {c : Fin n → Bool} {p u a b : Fin n} (X : Config n 3) (hgp : GeneralPosition X) (h : Roles c p u a b)
include hgp h

/-- The side `ua → ub` (the hull facet `{u, a, b}`). -/
lemma Roles.Psi_side_AB (qA qB qC qD θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Psi X hgp h qA qB qC qD ((1 - θ) • emid X u a + θ • emid X u b) = (1 - θ) • parab qA + θ • parab qB := by
  have e : (1 - θ) • emid X u a + θ • emid X u b = ptw X p u a b 1 (1 - θ) := by
    rw [ptw_AB]; congr 2; ring
  rw [e, Psi_ptw, pmap_side_AB _ _ _ _ (by linarith)]
  congr 2; ring

/-- The side `ua → pa` (the hull facet `{p, u, a}`). -/
lemma Roles.Psi_side_AC (qA qB qC qD θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Psi X hgp h qA qB qC qD ((1 - θ) • emid X u a + θ • emid X p a) = (1 - θ) • parab qA + θ • parab qC := by
  have e : (1 - θ) • emid X u a + θ • emid X p a = ptw X p u a b (1 - θ) 1 := by
    rw [ptw_AC]; congr 2; ring
  rw [e, Psi_ptw, pmap_side_AC _ _ _ _ (by linarith)]
  congr 2; ring

/-- The side `pa → pb` (the hull facet `{p, a, b}`). -/
lemma Roles.Psi_side_CD (qA qB qC qD θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Psi X hgp h qA qB qC qD ((1 - θ) • emid X p a + θ • emid X p b) = (1 - θ) • parab qC + θ • parab qD := by
  have e : (1 - θ) • emid X p a + θ • emid X p b = ptw X p u a b 0 (1 - θ) := by
    rw [ptw_CD]; congr 2; ring
  rw [e, Psi_ptw, pmap_side_CD _ _ _ _ (by linarith)]
  congr 2; ring

/-- The side `pb → ub` (the hull facet `{p, u, b}`). -/
lemma Roles.Psi_side_DB (qA qB qC qD θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Psi X hgp h qA qB qC qD ((1 - θ) • emid X p b + θ • emid X u b) = (1 - θ) • parab qD + θ • parab qB := by
  have e : (1 - θ) • emid X p b + θ • emid X u b = ptw X p u a b θ 0 := by
    rw [ptw_DB, add_comm]
  rw [e, Psi_ptw, pmap_side_DB _ _ _ _ h1, add_comm]

/-- A point of the tile on the facet `{u, a, b}` (the coordinate of `p` vanishes) is on the facet segment. -/
lemma Roles.face_of_tw_zero {y : Fin 3 → ℝ} (hy : y ∈ tileLevel X (roleTile p u a b) c)
    (hp : twr X hgp h p y = 0) : y ∈ tileLevel X {u, a, b} c := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h.level_eq_ptw X hgp hy
  obtain ⟨-, -, -, -, h5⟩ := (h.mem_level_iff X hgp y).mp hy
  have hu1 : 2 * twr X hgp h u y = 1 := by linarith
  rw [tileLevel_face X h.ua h.ub h.ab h.cua (by rw [← h.cab]; exact h.cua)]
  rw [e, hu1, ptw_AB]
  exact ⟨2 * twr X hgp h a y, 1 - 2 * twr X hgp h a y, h3, by linarith, by ring, rfl⟩

lemma Roles.mem_AC {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) • emid X u a + θ • emid X p a ∈ tileLevel X (roleTile p u a b) c := by
  have := h.ptw_mem_level X hgp (σ := 1 - θ) (ρ := 1) (by linarith) (by linarith) (by norm_num) le_rfl
  rwa [ptw_AC, sub_sub_cancel] at this

lemma Roles.mem_CD {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) • emid X p a + θ • emid X p b ∈ tileLevel X (roleTile p u a b) c := by
  have := h.ptw_mem_level X hgp (σ := 0) (ρ := 1 - θ) le_rfl (by norm_num) (by linarith) (by linarith)
  rwa [ptw_CD, sub_sub_cancel] at this

lemma Roles.mem_DB {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) • emid X p b + θ • emid X u b ∈ tileLevel X (roleTile p u a b) c := by
  have := h.ptw_mem_level X hgp (σ := θ) (ρ := 0) h0 h1 le_rfl (by norm_num)
  rwa [ptw_DB, add_comm] at this

end Sides

end Laminar
