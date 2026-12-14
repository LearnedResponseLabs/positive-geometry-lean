/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallSides

/-! # Laminar, layer 6 (batch 3): the model of one quadrilateral

A quadrilateral of the disk is the square `[0,1]²` with corners `A = (1,1)`, `C = (0,1)`, `D = (0,0)`, `B = (1,0)`.
Its model is the piecewise-affine map `pmap` onto the quadrilateral with corners the parabola points of parameters
`a, c, d, b`: the triangle `a, c, b` on `σ + ρ ≥ 1` and the triangle `c, d, b` on `σ + ρ ≤ 1`. -/

noncomputable section
namespace Laminar

/-- The piecewise-affine model of a quadrilateral: corner `A = (1,1) ↦ a`, `B = (1,0) ↦ b`, `C = (0,1) ↦ c`,
`D = (0,0) ↦ d`. -/
def pmap (a b c d : ℝ) (σ ρ : ℝ) : Pl :=
  (max 0 (σ + ρ - 1)) • parab a + (σ - max 0 (σ + ρ - 1)) • parab b +
    (ρ - max 0 (σ + ρ - 1)) • parab c + (1 - σ - ρ + max 0 (σ + ρ - 1)) • parab d

/-- The orientation conditions on the four corners: `a, c, d, b` in counterclockwise order. -/
structure Quad4 (a b c d : ℝ) : Prop where
  c_right : omg a b c < 0
  d_right : omg a b d < 0
  a_left : 0 < omg c b a
  d_right_cb : omg c b d < 0

lemma Quad4.ne_ab {a b c d : ℝ} (h : Quad4 a b c d) : a ≠ b := (omg_ne_neg h.c_right).1
lemma Quad4.ne_ac {a b c d : ℝ} (h : Quad4 a b c d) : a ≠ c := (omg_ne_neg h.c_right).2.1
lemma Quad4.ne_bc {a b c d : ℝ} (h : Quad4 a b c d) : b ≠ c := (omg_ne_neg h.c_right).2.2
lemma Quad4.ne_ad {a b c d : ℝ} (h : Quad4 a b c d) : a ≠ d := (omg_ne_neg h.d_right).2.1
lemma Quad4.ne_bd {a b c d : ℝ} (h : Quad4 a b c d) : b ≠ d := (omg_ne_neg h.d_right).2.2
lemma Quad4.ne_cd {a b c d : ℝ} (h : Quad4 a b c d) : c ≠ d := (omg_ne_neg h.d_right_cb).2.1

lemma pmap_continuous (a b c d : ℝ) : Continuous (fun p : ℝ × ℝ => pmap a b c d p.1 p.2) := by
  unfold pmap
  fun_prop

/-- The weights of `pmap` as a convex combination of the four corner points. -/
lemma pmap_coord0 (a b c d σ ρ : ℝ) : (pmap a b c d σ ρ) 0 =
    max 0 (σ + ρ - 1) * a + (σ - max 0 (σ + ρ - 1)) * b + (ρ - max 0 (σ + ρ - 1)) * c +
      (1 - σ - ρ + max 0 (σ + ρ - 1)) * d := by
  simp [pmap]

lemma pmap_coord1 (a b c d σ ρ : ℝ) : (pmap a b c d σ ρ) 1 =
    max 0 (σ + ρ - 1) * a ^ 2 + (σ - max 0 (σ + ρ - 1)) * b ^ 2 + (ρ - max 0 (σ + ρ - 1)) * c ^ 2 +
      (1 - σ - ρ + max 0 (σ + ρ - 1)) * d ^ 2 := by
  simp [pmap]

/-- The directed chord function of two corners on the chord, evaluated on `pmap`. -/
lemma chordL_pmap (A B a b c d σ ρ : ℝ) :
    chordL A B (pmap a b c d σ ρ) =
      max 0 (σ + ρ - 1) * omg A B a + (σ - max 0 (σ + ρ - 1)) * omg A B b +
      (ρ - max 0 (σ + ρ - 1)) * omg A B c + (1 - σ - ρ + max 0 (σ + ρ - 1)) * omg A B d := by
  simp only [chordL, pmap_coord0, pmap_coord1, omg]
  ring

lemma pmap_hi (a b c d : ℝ) {σ ρ : ℝ} (h : 1 ≤ σ + ρ) :
    pmap a b c d σ ρ = (σ + ρ - 1) • parab a + (1 - ρ) • parab b + (1 - σ) • parab c := by
  have hm : max 0 (σ + ρ - 1) = σ + ρ - 1 := max_eq_right (by linarith)
  unfold pmap
  rw [hm]
  have e1 : σ - (σ + ρ - 1) = 1 - ρ := by ring
  have e2 : ρ - (σ + ρ - 1) = 1 - σ := by ring
  have e3 : 1 - σ - ρ + (σ + ρ - 1) = 0 := by ring
  rw [e1, e2, e3, zero_smul, add_zero]

lemma pmap_lo (a b c d : ℝ) {σ ρ : ℝ} (h : σ + ρ ≤ 1) :
    pmap a b c d σ ρ = σ • parab b + ρ • parab c + (1 - σ - ρ) • parab d := by
  have hm : max 0 (σ + ρ - 1) = 0 := max_eq_left (by linarith)
  unfold pmap
  rw [hm]
  simp

/-- The four sides of the square. -/
lemma pmap_side_AB (a b c d : ℝ) {ρ : ℝ} (h : 0 ≤ ρ) :
    pmap a b c d 1 ρ = ρ • parab a + (1 - ρ) • parab b := by
  rw [pmap_hi a b c d (by linarith)]
  simp

lemma pmap_side_AC (a b c d : ℝ) {σ : ℝ} (h : 0 ≤ σ) :
    pmap a b c d σ 1 = σ • parab a + (1 - σ) • parab c := by
  rw [pmap_hi a b c d (by linarith)]
  simp

lemma pmap_side_CD (a b c d : ℝ) {ρ : ℝ} (h : ρ ≤ 1) :
    pmap a b c d 0 ρ = ρ • parab c + (1 - ρ) • parab d := by
  rw [pmap_lo a b c d (by linarith)]
  simp

lemma pmap_side_DB (a b c d : ℝ) {σ : ℝ} (h : σ ≤ 1) :
    pmap a b c d σ 0 = σ • parab b + (1 - σ) • parab d := by
  rw [pmap_lo a b c d (by linarith)]
  simp

/-- The model quadrilateral lies on the right of the side `a → b`, and touches it only along the side `σ = 1`. -/
lemma chordL_pmap_nonpos {a b c d σ ρ : ℝ} (h : Quad4 a b c d) (hσ1 : σ ≤ 1) (hρ0 : 0 ≤ ρ)
    (hσ0 : 0 ≤ σ) (hρ1 : ρ ≤ 1) :
    chordL a b (pmap a b c d σ ρ) ≤ 0 ∧ (chordL a b (pmap a b c d σ ρ) = 0 → σ = 1) := by
  rw [chordL_pmap]
  have hKc := h.c_right
  have hKd := h.d_right
  have h0a : omg a b a = 0 := by simp [omg]
  have h0b : omg a b b = 0 := by simp [omg]
  rw [h0a, h0b]
  by_cases hh : 1 ≤ σ + ρ
  · have hm : max 0 (σ + ρ - 1) = σ + ρ - 1 := max_eq_right (by linarith)
    rw [hm]
    have e : 1 - σ - ρ + (σ + ρ - 1) = 0 := by ring
    rw [e]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ 1 - σ by linarith) (show 0 ≤ -omg a b c by linarith)]
    · intro h0
      have : (ρ - (σ + ρ - 1)) * omg a b c = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · linarith
      · linarith
  · have hm : max 0 (σ + ρ - 1) = 0 := max_eq_left (by linarith)
    rw [hm]
    push Not at hh
    constructor
    · nlinarith [mul_nonneg hρ0 (show 0 ≤ -omg a b c by linarith),
        mul_nonneg (show 0 ≤ 1 - σ - ρ by linarith) (show 0 ≤ -omg a b d by linarith)]
    · intro h0
      nlinarith [mul_nonneg hρ0 (show 0 ≤ -omg a b c by linarith),
        mul_pos (show 0 < 1 - σ - ρ by linarith) (show 0 < -omg a b d by linarith)]

/-- The chord function of the diagonal `c → b` on the model quadrilateral. -/
lemma chordL_cb_pmap (a b c d σ ρ : ℝ) :
    chordL c b (pmap a b c d σ ρ) =
      max 0 (σ + ρ - 1) * omg c b a + (1 - σ - ρ + max 0 (σ + ρ - 1)) * omg c b d := by
  rw [chordL_pmap]
  have h0b : omg c b b = 0 := by simp [omg]
  have h0c : omg c b c = 0 := by simp [omg]
  rw [h0b, h0c]; ring

/-- The model map is injective. -/
lemma pmap_inj {a b c d σ ρ σ' ρ' : ℝ} (h : Quad4 a b c d)
    (heq : pmap a b c d σ ρ = pmap a b c d σ' ρ') : σ = σ' ∧ ρ = ρ' := by
  have hK1 := h.a_left
  have hK2 := h.d_right_cb
  have hL : chordL c b (pmap a b c d σ ρ) = chordL c b (pmap a b c d σ' ρ') := by rw [heq]
  rw [chordL_cb_pmap, chordL_cb_pmap] at hL
  have key_hi : 1 ≤ σ + ρ → 1 ≤ σ' + ρ' → σ = σ' ∧ ρ = ρ' := by
    intro h1 h2
    rw [pmap_hi a b c d h1, pmap_hi a b c d h2] at heq
    have e0 := congrArg (fun z : Pl => z 0) heq
    have e1 := congrArg (fun z : Pl => z 1) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, parab_zero, parab_one] at e0 e1
    obtain ⟨d1, d2, d3⟩ := par3_indep h.ne_ab h.ne_ac h.ne_bc
      (d₁ := σ + ρ - (σ' + ρ')) (d₂ := ρ' - ρ) (d₃ := σ' - σ) (by ring)
      (by linear_combination e0) (by linear_combination e1)
    constructor <;> linarith
  have key_lo : σ + ρ ≤ 1 → σ' + ρ' ≤ 1 → σ = σ' ∧ ρ = ρ' := by
    intro h1 h2
    rw [pmap_lo a b c d h1, pmap_lo a b c d h2] at heq
    have e0 := congrArg (fun z : Pl => z 0) heq
    have e1 := congrArg (fun z : Pl => z 1) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, parab_zero, parab_one] at e0 e1
    obtain ⟨d1, d2, d3⟩ := par3_indep h.ne_bc h.ne_bd h.ne_cd
      (d₁ := σ - σ') (d₂ := ρ - ρ') (d₃ := (1 - σ - ρ) - (1 - σ' - ρ')) (by ring)
      (by linear_combination e0) (by linear_combination e1)
    constructor <;> linarith
  rcases le_total 1 (σ + ρ) with h1 | h1 <;> rcases le_total 1 (σ' + ρ') with h2 | h2
  · exact key_hi h1 h2
  · have m1 : max 0 (σ + ρ - 1) = σ + ρ - 1 := max_eq_right (by linarith)
    have m2 : max 0 (σ' + ρ' - 1) = 0 := max_eq_left (by linarith)
    rw [m1, m2] at hL
    have : σ + ρ = 1 := by nlinarith
    exact key_lo (by linarith) h2
  · have m1 : max 0 (σ + ρ - 1) = 0 := max_eq_left (by linarith)
    have m2 : max 0 (σ' + ρ' - 1) = σ' + ρ' - 1 := max_eq_right (by linarith)
    rw [m1, m2] at hL
    have : σ' + ρ' = 1 := by nlinarith
    exact key_lo h1 (by linarith)
  · exact key_lo h1 h2

/-- The points of a triangle with corners `p, q, r`. -/
lemma mem_hull_triple {p q r z : Pl} :
    z ∈ convexHull ℝ {p, q, r} ↔
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ α • p + β • q + γ • r = z := by
  constructor
  · intro hz
    rw [convexHull_insert (by simp), convexHull_pair] at hz
    obtain ⟨x, hx, w, hw, hzw⟩ := mem_convexJoin.mp hz
    rw [Set.mem_singleton_iff] at hx
    subst hx
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hw
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hzw
    refine ⟨s, t * u, t * v, hs, mul_nonneg ht hu, mul_nonneg ht hv, ?_, ?_⟩
    · rw [add_assoc, ← mul_add, huv, mul_one, hst]
    · simp only [smul_add, smul_smul]; abel
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    have hc := convex_convexHull ℝ ({p, q, r} : Set Pl)
    have hp : p ∈ convexHull ℝ {p, q, r} := subset_convexHull ℝ _ (by simp)
    have hq : q ∈ convexHull ℝ {p, q, r} := subset_convexHull ℝ _ (by simp)
    have hr : r ∈ convexHull ℝ {p, q, r} := subset_convexHull ℝ _ (by simp)
    have := hc.sum_mem (t := Finset.univ) (w := ![α, β, γ]) (z := ![p, q, r])
      (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, hs])
      (by intro i _; fin_cases i <;> simpa)
    simpa [Fin.sum_univ_three] using this

/-- The model quadrilateral is the union of the triangles `a, c, b` and `c, d, b`. -/
lemma pmap_mem_union (a b c d : ℝ) {σ ρ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    pmap a b c d σ ρ ∈ convexHull ℝ {parab a, parab c, parab b} ∪ convexHull ℝ {parab c, parab d, parab b} := by
  rcases le_total 1 (σ + ρ) with h | h
  · left
    rw [pmap_hi a b c d h]
    exact mem_hull_triple.mpr ⟨σ + ρ - 1, 1 - σ, 1 - ρ, by linarith, by linarith, by linarith, by ring, by abel⟩
  · right
    rw [pmap_lo a b c d h]
    exact mem_hull_triple.mpr ⟨ρ, 1 - σ - ρ, σ, hρ0, by linarith, hσ0, by ring, by abel⟩

lemma exists_pmap_of_mem_union (a b c d : ℝ) {z : Pl}
    (hz : z ∈ convexHull ℝ {parab a, parab c, parab b} ∪ convexHull ℝ {parab c, parab d, parab b}) :
    ∃ σ ρ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ ρ ∧ ρ ≤ 1 ∧ pmap a b c d σ ρ = z := by
  rcases hz with hz | hz
  · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := mem_hull_triple.mp hz
    refine ⟨α + γ, α + β, by linarith, by linarith, by linarith, by linarith, ?_⟩
    rw [pmap_hi a b c d (by linarith)]
    have e1 : α + γ + (α + β) - 1 = α := by linarith
    have e2 : 1 - (α + β) = γ := by linarith
    have e3 : 1 - (α + γ) = β := by linarith
    rw [e1, e2, e3]; abel
  · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := mem_hull_triple.mp hz
    refine ⟨γ, α, hγ, by linarith, hα, by linarith, ?_⟩
    rw [pmap_lo a b c d (by linarith)]
    have e1 : 1 - γ - α = β := by linarith
    rw [e1]; abel

end Laminar
