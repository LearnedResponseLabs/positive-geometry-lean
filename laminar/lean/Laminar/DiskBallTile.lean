/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallCoord
import Laminar.DiskBallTileMap

/-! # Laminar, layer 6 (batch 3): a tile with its four roles

A tile `{p, u, a, b}` of a balanced stacked fill: `p, u` have one colour and `a, b` the other, and `F = {u, a, b}` is
the face the label `p` was stacked on (or any face, for the first tile). Its level set is the square `[0,1]²` in
the coordinates `σ = 2 w_u`, `ρ = 2 w_a`; the corners `ua = (1,1)`, `pa = (0,1)`, `pb = (0,0)`, `ub = (1,0)` are the
mixed edges. The model of the tile is `pmap` composed with these coordinates. -/

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- The four roles of the labels of a tile. -/
structure Roles (c : Fin n → Bool) (p u a b : Fin n) : Prop where
  pu : p ≠ u
  pa : p ≠ a
  pb : p ≠ b
  ua : u ≠ a
  ub : u ≠ b
  ab : a ≠ b
  cpu : c p = c u
  cab : c a = c b
  cua : c u ≠ c a

/-- The tile with the four roles. -/
def roleTile (p u a b : Fin n) : Finset (Fin n) := {p, u, a, b}

section
variable {c : Fin n → Bool} {p u a b : Fin n}

lemma Roles.sum {α : Type*} [AddCommMonoid α] (h : Roles c p u a b) (f : Fin n → α) :
    ∑ i ∈ roleTile p u a b, f i = f p + f u + f a + f b := by
  unfold roleTile
  rw [Finset.sum_insert (by simp [h.pu, h.pa, h.pb]), Finset.sum_insert (by simp [h.ua, h.ub]),
    Finset.sum_insert (by simp [h.ab]), Finset.sum_singleton]
  abel

lemma Roles.card (h : Roles c p u a b) : (roleTile p u a b).card = 4 := by
  unfold roleTile
  rw [Finset.card_insert_of_notMem (by simp [h.pu, h.pa, h.pb]),
    Finset.card_insert_of_notMem (by simp [h.ua, h.ub]), Finset.card_pair h.ab]

lemma Roles.mem_iff (_ : Roles c p u a b) {i : Fin n} : i ∈ roleTile p u a b ↔ i = p ∨ i = u ∨ i = a ∨ i = b := by
  simp [roleTile]

/-- The coordinates of the tile. -/
abbrev twr (X : Config n 3) (hgp : GeneralPosition X) (h : Roles c p u a b) (i : Fin n) (y : Fin 3 → ℝ) : ℝ :=
  tw X hgp (roleTile p u a b) h.card i y

lemma Roles.sum_tw (X : Config n 3) (hgp : GeneralPosition X) (h : Roles c p u a b) (y : Fin 3 → ℝ) :
    twr X hgp h p y + twr X hgp h u y + twr X hgp h a y + twr X hgp h b y = 1 := by
  rw [← h.sum (fun i => twr X hgp h i y)]
  exact tw_sum X hgp h.card y

/-- The classes of colour: `p, u` against `a, b`. -/
lemma Roles.filter_true_of_true (h : Roles c p u a b) (hu : c u = true) :
    (roleTile p u a b).filter (fun i => c i = true) = {p, u} := by
  have hp : c p = true := h.cpu.trans hu
  have ha : c a = false := by
    have := h.cua; cases hh : c a <;> simp_all
  have hb : c b = false := by rw [← h.cab]; exact ha
  simp [roleTile, Finset.filter_insert, Finset.filter_singleton, hp, hu, ha, hb]

lemma Roles.filter_true_of_false (h : Roles c p u a b) (hu : c u = false) :
    (roleTile p u a b).filter (fun i => c i = true) = {a, b} := by
  have hp : c p = false := h.cpu.trans hu
  have ha : c a = true := by
    have := h.cua; cases hh : c a <;> simp_all
  have hb : c b = true := by rw [← h.cab]; exact ha
  simp [roleTile, Finset.filter_insert, Finset.filter_singleton, hp, hu, ha, hb]

/-- The midpoint of the edge `{x, y}`. -/
def emid (X : Config n 3) (x y : Fin n) : Fin 3 → ℝ := (1 / 2 : ℝ) • (X x + X y)

lemma emid_eq_midpoint (X : Config n 3) (x y : Fin n) : emid X x y = midpoint ℝ (X x) (X y) := by
  rw [midpoint_eq_smul_add]; simp [emid]

lemma emid_comm (X : Config n 3) (x y : Fin n) : emid X x y = emid X y x := by
  simp [emid, add_comm]

/-- The point of the tile with coordinates `σ, ρ`. -/
def ptw (X : Config n 3) (p u a b : Fin n) (σ ρ : ℝ) : Fin 3 → ℝ :=
  ((1 - σ) / 2) • X p + (σ / 2) • X u + (ρ / 2) • X a + ((1 - ρ) / 2) • X b

lemma ptw_AB (X : Config n 3) (p u a b : Fin n) (ρ : ℝ) :
    ptw X p u a b 1 ρ = ρ • emid X u a + (1 - ρ) • emid X u b := by
  funext i; simp [ptw, emid]; ring

lemma ptw_AC (X : Config n 3) (p u a b : Fin n) (σ : ℝ) :
    ptw X p u a b σ 1 = σ • emid X u a + (1 - σ) • emid X p a := by
  funext i; simp [ptw, emid]; ring

lemma ptw_CD (X : Config n 3) (p u a b : Fin n) (ρ : ℝ) :
    ptw X p u a b 0 ρ = ρ • emid X p a + (1 - ρ) • emid X p b := by
  funext i; simp [ptw, emid]; ring

lemma ptw_DB (X : Config n 3) (p u a b : Fin n) (σ : ℝ) :
    ptw X p u a b σ 0 = σ • emid X u b + (1 - σ) • emid X p b := by
  funext i; simp [ptw, emid]; ring

variable (X : Config n 3) (hgp : GeneralPosition X) (h : Roles c p u a b)
include hgp h

lemma Roles.tw_ptw (σ ρ : ℝ) :
    twr X hgp h p (ptw X p u a b σ ρ) = (1 - σ) / 2 ∧ twr X hgp h u (ptw X p u a b σ ρ) = σ / 2 ∧
    twr X hgp h a (ptw X p u a b σ ρ) = ρ / 2 ∧ twr X hgp h b (ptw X p u a b σ ρ) = (1 - ρ) / 2 := by
  classical
  let w : Fin n → ℝ := fun i => if i = p then (1 - σ) / 2 else if i = u then σ / 2 else
    if i = a then ρ / 2 else if i = b then (1 - ρ) / 2 else 0
  have hwp : w p = (1 - σ) / 2 := by simp [w]
  have hwu : w u = σ / 2 := by simp [w, h.pu.symm]
  have hwa : w a = ρ / 2 := by simp [w, h.pa.symm, h.ua.symm]
  have hwb : w b = (1 - ρ) / 2 := by simp [w, h.pb.symm, h.ub.symm, h.ab.symm]
  have hs : ∑ i ∈ roleTile p u a b, w i = 1 := by
    rw [h.sum, hwp, hwu, hwa, hwb]; ring
  have hy : ptw X p u a b σ ρ = ∑ i ∈ roleTile p u a b, w i • X i := by
    rw [h.sum, hwp, hwu, hwa, hwb]; rfl
  have := tw_eq_of_comb X hgp h.card hs hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (this p (by simp [roleTile])).trans hwp
  · exact (this u (by simp [roleTile])).trans hwu
  · exact (this a (by simp [roleTile])).trans hwa
  · exact (this b (by simp [roleTile])).trans hwb

lemma Roles.mem_level_iff (y : Fin 3 → ℝ) :
    y ∈ tileLevel X (roleTile p u a b) c ↔
      0 ≤ twr X hgp h p y ∧ 0 ≤ twr X hgp h u y ∧ 0 ≤ twr X hgp h a y ∧ 0 ≤ twr X hgp h b y ∧
        twr X hgp h p y + twr X hgp h u y = 1 / 2 := by
  rw [mem_tileLevel_iff X hgp h.card]
  have hs := h.sum_tw X hgp y
  have hnn : (∀ i ∈ roleTile p u a b, 0 ≤ twr X hgp h i y) ↔
      (0 ≤ twr X hgp h p y ∧ 0 ≤ twr X hgp h u y ∧ 0 ≤ twr X hgp h a y ∧ 0 ≤ twr X hgp h b y) := by
    constructor
    · intro H
      exact ⟨H p (by simp [roleTile]), H u (by simp [roleTile]), H a (by simp [roleTile]),
        H b (by simp [roleTile])⟩
    · rintro ⟨h1, h2, h3, h4⟩ i hi
      simp only [roleTile, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> assumption
  rw [hnn]
  by_cases hu : c u = true
  · rw [h.filter_true_of_true hu, Finset.sum_pair h.pu]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, h1⟩
    · rintro ⟨h0, h1, h2, h3, h4⟩; exact ⟨⟨h0, h1, h2, h3⟩, h4⟩
  · have hu' : c u = false := by simpa using hu
    rw [h.filter_true_of_false hu', Finset.sum_pair h.ab]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, by linarith⟩
    · rintro ⟨h0, h1, h2, h3, h4⟩; exact ⟨⟨h0, h1, h2, h3⟩, by linarith⟩

lemma Roles.ptw_mem_level {σ ρ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ptw X p u a b σ ρ ∈ tileLevel X (roleTile p u a b) c := by
  rw [h.mem_level_iff X hgp]
  obtain ⟨e1, e2, e3, e4⟩ := h.tw_ptw X hgp σ ρ
  rw [e1, e2, e3, e4]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by ring⟩

lemma Roles.level_eq_ptw {y : Fin 3 → ℝ} (hy : y ∈ tileLevel X (roleTile p u a b) c) :
    y = ptw X p u a b (2 * twr X hgp h u y) (2 * twr X hgp h a y) ∧
    0 ≤ 2 * twr X hgp h u y ∧ 2 * twr X hgp h u y ≤ 1 ∧ 0 ≤ 2 * twr X hgp h a y ∧
      2 * twr X hgp h a y ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (h.mem_level_iff X hgp y).mp hy
  have hs := h.sum_tw X hgp y
  refine ⟨?_, by linarith, by linarith, by linarith, by linarith⟩
  have := tw_comb X hgp h.card y
  rw [h.sum] at this
  conv_lhs => rw [this]
  unfold ptw
  have e1 : twr X hgp h p y = (1 - 2 * twr X hgp h u y) / 2 := by linarith
  have e2 : twr X hgp h b y = (1 - 2 * twr X hgp h a y) / 2 := by linarith
  rw [← e1, ← e2]
  congr 3 <;> ring

/-- The model of the tile: the corners `ua, pa, pb, ub` go to the parabola points of parameters `qA, qC, qD, qB`. -/
def Psi (qA qB qC qD : ℝ) (y : Fin 3 → ℝ) : Pl :=
  pmap qA qB qC qD (2 * twr X hgp h u y) (2 * twr X hgp h a y)

lemma Psi_continuous (qA qB qC qD : ℝ) : Continuous (Psi X hgp h qA qB qC qD) := by
  show Continuous fun y : Fin 3 → ℝ => pmap qA qB qC qD (2 * twr X hgp h u y) (2 * twr X hgp h a y)
  have hu : Continuous fun y : Fin 3 → ℝ => twr X hgp h u y := tw_continuous X hgp h.card u
  have ha : Continuous fun y : Fin 3 → ℝ => twr X hgp h a y := tw_continuous X hgp h.card a
  have h1 : Continuous fun y : Fin 3 → ℝ => ((2 * twr X hgp h u y, 2 * twr X hgp h a y) : ℝ × ℝ) :=
    (hu.const_mul 2).prodMk (ha.const_mul 2)
  exact Continuous.comp (g := fun p : ℝ × ℝ => pmap qA qB qC qD p.1 p.2)
    (f := fun y : Fin 3 → ℝ => ((2 * twr X hgp h u y, 2 * twr X hgp h a y) : ℝ × ℝ))
    (pmap_continuous qA qB qC qD) h1

lemma Psi_ptw (qA qB qC qD σ ρ : ℝ) :
    Psi X hgp h qA qB qC qD (ptw X p u a b σ ρ) = pmap qA qB qC qD σ ρ := by
  obtain ⟨-, e2, e3, -⟩ := h.tw_ptw X hgp σ ρ
  unfold Psi
  rw [e2, e3]
  congr 1 <;> ring

lemma Psi_injOn {qA qB qC qD : ℝ} (hq : Quad4 qA qB qC qD) :
    Set.InjOn (Psi X hgp h qA qB qC qD) (tileLevel X (roleTile p u a b) c) := by
  intro y₁ hy₁ y₂ hy₂ heq
  obtain ⟨e₁, -⟩ := h.level_eq_ptw X hgp hy₁
  obtain ⟨e₂, -⟩ := h.level_eq_ptw X hgp hy₂
  have heq' : pmap qA qB qC qD (2 * twr X hgp h u y₁) (2 * twr X hgp h a y₁) =
      pmap qA qB qC qD (2 * twr X hgp h u y₂) (2 * twr X hgp h a y₂) := heq
  obtain ⟨hσ, hρ⟩ := pmap_inj hq heq'
  calc y₁ = ptw X p u a b (2 * twr X hgp h u y₁) (2 * twr X hgp h a y₁) := e₁
    _ = ptw X p u a b (2 * twr X hgp h u y₂) (2 * twr X hgp h a y₂) := by rw [hσ, hρ]
    _ = y₂ := e₂.symm

lemma Psi_image {qA qB qC qD : ℝ} (hq : Quad4 qA qB qC qD) :
    Psi X hgp h qA qB qC qD '' tileLevel X (roleTile p u a b) c =
      convexHull ℝ {parab qA, parab qC, parab qB} ∪ convexHull ℝ {parab qC, parab qD, parab qB} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨e, h1, h2, h3, h4⟩ := h.level_eq_ptw X hgp hy
    have : Psi X hgp h qA qB qC qD y = pmap qA qB qC qD (2 * twr X hgp h u y) (2 * twr X hgp h a y) := rfl
    rw [this]
    exact pmap_mem_union qA qB qC qD h1 h2 h3 h4
  · intro z hz
    obtain ⟨σ, ρ, h1, h2, h3, h4, rfl⟩ := exists_pmap_of_mem_union qA qB qC qD hz
    exact ⟨ptw X p u a b σ ρ, h.ptw_mem_level X hgp h1 h2 h3 h4, Psi_ptw X hgp h _ _ _ _ _ _⟩

lemma Psi_nonpos {qA qB qC qD : ℝ} (hq : Quad4 qA qB qC qD) {y : Fin 3 → ℝ}
    (hy : y ∈ tileLevel X (roleTile p u a b) c) :
    chordL qA qB (Psi X hgp h qA qB qC qD y) ≤ 0 ∧
      (0 ≤ chordL qA qB (Psi X hgp h qA qB qC qD y) → twr X hgp h p y = 0) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := h.level_eq_ptw X hgp hy
  obtain ⟨-, -, -, -, h5⟩ := (h.mem_level_iff X hgp y).mp hy
  have hh := chordL_pmap_nonpos hq h2 h3 h1 h4
  refine ⟨hh.1, fun h0 => ?_⟩
  have := hh.2 (le_antisymm hh.1 h0)
  change 2 * twr X hgp h u y = 1 at this
  linarith

end

end Laminar
