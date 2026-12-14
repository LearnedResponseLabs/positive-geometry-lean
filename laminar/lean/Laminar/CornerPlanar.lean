/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib

/-! # Laminar, layer 6 (batch 4): the planar lemma behind `prop:corner`

Strict separation of finitely many signed points of the plane by a line `a + μ b + l = 0` (a non-vertical line, the
points of positive sign above it), when the abscissae `b` are pairwise distinct: it exists as soon as no point lies on
the wrong side of the chord of two points of the other sign that straddle it. The proof is Helly's theorem in the
space of lines `(μ, l)`, with the case of three points done by prescribing the values of the line. -/

noncomputable section

namespace Laminar

/-- The weights step of the three-point lemma: for `e₁, e₃ = ±1`, and `δ` positive when both are `-1`, some positive
`r₁, r₃` make `e₁ w₁ r₁ + e₃ w₃ r₃ + δ` positive. -/
lemma planar_weights {w1 w3 e1 e3 δ : ℝ} (hw1 : 0 < w1) (hw3 : 0 < w3) (hw : w1 + w3 = 1)
    (he1 : e1 = 1 ∨ e1 = -1) (he3 : e3 = 1 ∨ e3 = -1) (hδ : e1 = -1 → e3 = -1 → 0 < δ) :
    ∃ r1 r3 : ℝ, 0 < r1 ∧ 0 < r3 ∧ 0 < e1 * w1 * r1 + e3 * w3 * r3 + δ := by
  rcases he1 with rfl | rfl <;> rcases he3 with rfl | rfl
  · refine ⟨1 + |δ|, 1 + |δ|, by positivity, by positivity, ?_⟩
    have := neg_abs_le δ
    nlinarith [abs_nonneg δ]
  · refine ⟨(1 + w3 + |δ|) / w1, 1, by positivity, one_pos, ?_⟩
    have := neg_abs_le δ
    have h1 : w1 * ((1 + w3 + |δ|) / w1) = 1 + w3 + |δ| := by field_simp
    nlinarith [abs_nonneg δ]
  · refine ⟨1, (1 + w1 + |δ|) / w3, one_pos, by positivity, ?_⟩
    have := neg_abs_le δ
    have h1 : w3 * ((1 + w1 + |δ|) / w3) = 1 + w1 + |δ| := by field_simp
    nlinarith [abs_nonneg δ]
  · have h := hδ rfl rfl
    refine ⟨δ / 2, δ / 2, by positivity, by positivity, ?_⟩
    nlinarith

/-- **Three points with increasing abscissae.** -/
lemma planar_three_sorted {b1 b2 b3 a1 a2 a3 s1 s2 s3 : ℝ} (h12 : b1 < b2) (h23 : b2 < b3)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (hmid : s1 = s3 → s2 = -s1 → 0 < s2 * ((a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1))) :
    ∃ μ l : ℝ, 0 < s1 * (a1 + μ * b1 + l) ∧ 0 < s2 * (a2 + μ * b2 + l) ∧ 0 < s3 * (a3 + μ * b3 + l) := by
  have hb : 0 < b3 - b1 := by linarith
  set w1 : ℝ := (b3 - b2) / (b3 - b1) with hw1d
  set w3 : ℝ := (b2 - b1) / (b3 - b1) with hw3d
  have hw1 : 0 < w1 := div_pos (by linarith) hb
  have hw3 : 0 < w3 := div_pos (by linarith) hb
  have hw : w1 + w3 = 1 := by rw [hw1d, hw3d]; field_simp; ring
  set δ : ℝ := ((a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1)) / (b3 - b1) with hδd
  have hsq : ∀ s : ℝ, (s = 1 ∨ s = -1) → s * s = 1 := by rintro s (rfl | rfl) <;> norm_num
  have hE : ∃ r1 r3 : ℝ, 0 < r1 ∧ 0 < r3 ∧ 0 < (s2 * s1) * w1 * r1 + (s2 * s3) * w3 * r3 + s2 * δ := by
    apply planar_weights hw1 hw3 hw
    · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> norm_num
    · rcases hs3 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> norm_num
    · intro e1 e3
      have key : s1 = s3 ∧ s2 = -s1 := by
        rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;>
          first | (norm_num at e1; done) | (norm_num at e3; done) | norm_num
      have h13 : s1 = s3 := key.1
      have h2 : s2 = -s1 := key.2
      have := hmid h13 h2
      have hpos : 0 < s2 * δ := by
        rw [hδd]
        have : s2 * (((a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1)) / (b3 - b1)) =
            (s2 * ((a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1))) / (b3 - b1) := by ring
        rw [this]; exact div_pos ‹_› hb
      exact hpos
  obtain ⟨r1, r3, hr1, hr3, hr⟩ := hE
  -- the prescribed values at the end points
  set v1 : ℝ := s1 * r1
  set v3 : ℝ := s3 * r3
  set μ : ℝ := ((v3 - a3) - (v1 - a1)) / (b3 - b1) with hμ
  set l : ℝ := (v1 - a1) - μ * b1 with hl
  have e1 : a1 + μ * b1 + l = v1 := by rw [hl]; ring
  have e3 : a3 + μ * b3 + l = v3 := by
    rw [hl, hμ]; field_simp; ring
  have e2 : a2 + μ * b2 + l = w1 * v1 + w3 * v3 + δ := by
    rw [hl, hμ, hw1d, hw3d, hδd]; field_simp; ring
  refine ⟨μ, l, ?_, ?_, ?_⟩
  · rw [e1]; show 0 < s1 * (s1 * r1); rw [← mul_assoc, hsq s1 hs1, one_mul]; exact hr1
  · rw [e2]
    have : s2 * (w1 * v1 + w3 * v3 + δ) = (s2 * s1) * w1 * r1 + (s2 * s3) * w3 * r3 + s2 * δ := by
      simp only [v1, v3]; ring
    rw [this]; exact hr
  · rw [e3]; show 0 < s3 * (s3 * r3); rw [← mul_assoc, hsq s3 hs3, one_mul]; exact hr3


/-- **Two points** with distinct abscissae are always separated, whatever their signs. -/
lemma planar_two {b1 b2 a1 a2 s1 s2 : ℝ} (hb : b1 ≠ b2) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    ∃ μ l : ℝ, 0 < s1 * (a1 + μ * b1 + l) ∧ 0 < s2 * (a2 + μ * b2 + l) := by
  have hb' : b2 - b1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  have hsq : ∀ s : ℝ, (s = 1 ∨ s = -1) → s * s = 1 := by rintro s (rfl | rfl) <;> norm_num
  set μ : ℝ := ((s2 - a2) - (s1 - a1)) / (b2 - b1) with hμ
  set l : ℝ := (s1 - a1) - μ * b1 with hl
  have e1 : a1 + μ * b1 + l = s1 := by rw [hl]; ring
  have e2 : a2 + μ * b2 + l = s2 := by rw [hl, hμ]; field_simp; ring
  refine ⟨μ, l, ?_, ?_⟩
  · rw [e1, hsq s1 hs1]; norm_num
  · rw [e2, hsq s2 hs2]; norm_num

section helly

variable {ι : Type*}

/-- The open half plane of lines `(μ, l)` that put the point `z` on its side. -/
def planarSet (a b σ : ι → ℝ) (z : ι) : Set (ℝ × ℝ) :=
  {q | 0 < σ z * (a z + q.1 * b z + q.2)}

lemma planarSet_convex (a b σ : ι → ℝ) (z : ι) : Convex ℝ (planarSet a b σ z) := by
  intro x hx y hy p q hp hq hpq
  simp only [planarSet, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at *
  have h : σ z * (a z + (p * x.1 + q * y.1) * b z + (p * x.2 + q * y.2)) =
      p * (σ z * (a z + x.1 * b z + x.2)) + q * (σ z * (a z + y.1 * b z + y.2)) := by
    have : a z = (p + q) * a z := by rw [hpq]; ring
    calc _ = σ z * ((p + q) * a z + (p * x.1 + q * y.1) * b z + (p * x.2 + q * y.2)) := by rw [hpq]; ring
      _ = _ := by ring
  rw [h]
  rcases hp.eq_or_lt with h0 | h0
  · subst h0
    have : q = 1 := by linarith
    subst this; simpa using hy
  · have := mul_pos h0 hx
    rcases hq.eq_or_lt with h1 | h1
    · rw [← h1]; simpa using this
    · have := mul_pos h1 hy
      positivity

variable (s : Finset ι) (a b σ : ι → ℝ)

/-- Three distinct points of increasing abscissae, from the straddling hypothesis. -/
lemma planar_sorted_case (hσ : ∀ z ∈ s, σ z = 1 ∨ σ z = -1)
    (hH : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, b i < b j → b j < b k → σ i = σ k → σ j = -σ i →
      0 < σ j * ((a j - a i) * (b k - b i) - (a k - a i) * (b j - b i)))
    {p q r : ι} (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) (hpq : b p < b q) (hqr : b q < b r) :
    ∃ x : ℝ × ℝ, x ∈ planarSet a b σ p ∧ x ∈ planarSet a b σ q ∧ x ∈ planarSet a b σ r := by
  obtain ⟨μ, l, h1, h2, h3⟩ := planar_three_sorted hpq hqr (hσ p hp) (hσ q hq) (hσ r hr)
    (fun h13 h2 => hH p hp q hq r hr hpq hqr h13 h2)
  exact ⟨(μ, l), h1, h2, h3⟩

lemma planar_three_distinct (hσ : ∀ z ∈ s, σ z = 1 ∨ σ z = -1)
    (hb : ∀ z ∈ s, ∀ w ∈ s, b z = b w → z = w)
    (hH : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, b i < b j → b j < b k → σ i = σ k → σ j = -σ i →
      0 < σ j * ((a j - a i) * (b k - b i) - (a k - a i) * (b j - b i)))
    {x y z : ι} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ q : ℝ × ℝ, q ∈ planarSet a b σ x ∧ q ∈ planarSet a b σ y ∧ q ∈ planarSet a b σ z := by
  have nxy : b x ≠ b y := fun h => hxy (hb x hx y hy h)
  have nxz : b x ≠ b z := fun h => hxz (hb x hx z hz h)
  have nyz : b y ≠ b z := fun h => hyz (hb y hy z hz h)
  rcases lt_or_gt_of_ne nxy with h1 | h1 <;> rcases lt_or_gt_of_ne nxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne nyz with h3 | h3
  · obtain ⟨q, h⟩ := planar_sorted_case s a b σ hσ hH hx hy hz h1 h3; exact ⟨q, h.1, h.2.1, h.2.2⟩
  · obtain ⟨q, h⟩ := planar_sorted_case s a b σ hσ hH hx hz hy h2 h3; exact ⟨q, h.1, h.2.2, h.2.1⟩
  · exfalso; linarith
  · obtain ⟨q, h⟩ := planar_sorted_case s a b σ hσ hH hz hx hy h2 h1; exact ⟨q, h.2.1, h.2.2, h.1⟩
  · obtain ⟨q, h⟩ := planar_sorted_case s a b σ hσ hH hy hx hz h1 h2; exact ⟨q, h.2.1, h.1, h.2.2⟩
  · exfalso; linarith
  · obtain ⟨q, h⟩ := planar_sorted_case s a b σ hσ hH hy hz hx h3 h2; exact ⟨q, h.2.2, h.1, h.2.1⟩
  · obtain ⟨q, h⟩ := planar_sorted_case s a b σ hσ hH hz hy hx h3 h1; exact ⟨q, h.2.2, h.2.1, h.1⟩

/-- **Strict separation by a non-vertical line.** -/
theorem planar_separation (hσ : ∀ z ∈ s, σ z = 1 ∨ σ z = -1)
    (hb : ∀ z ∈ s, ∀ w ∈ s, b z = b w → z = w)
    (hH : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, b i < b j → b j < b k → σ i = σ k → σ j = -σ i →
      0 < σ j * ((a j - a i) * (b k - b i) - (a k - a i) * (b j - b i))) :
    ∃ μ l : ℝ, ∀ z ∈ s, 0 < σ z * (a z + μ * b z + l) := by
  classical
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have key : (⋂ z ∈ s, planarSet a b σ z).Nonempty := by
    apply Convex.helly_theorem' (𝕜 := ℝ) (F := planarSet a b σ) (s := s)
    · intro z _; exact planarSet_convex a b σ z
    · intro I hIs hIc
      rw [hfin] at hIc
      have hcases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · rw [Finset.card_eq_zero] at h0; subst h0; simp
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        have hx : x ∈ s := hIs (by simp)
        obtain ⟨μ, l, hh⟩ : ∃ μ l : ℝ, 0 < σ x * (a x + μ * b x + l) := by
          refine ⟨0, σ x - a x, ?_⟩
          rcases hσ x hx with h | h <;> rw [h] <;> norm_num
        exact ⟨(μ, l), by simpa [planarSet] using hh⟩
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
        have hx : x ∈ s := hIs (by simp)
        have hy : y ∈ s := hIs (by simp)
        obtain ⟨μ, l, h1, h2⟩ := planar_two (a1 := a x) (a2 := a y) (fun h => hxy (hb x hx y hy h))
          (hσ x hx) (hσ y hy)
        exact ⟨(μ, l), by simpa [planarSet, Set.mem_iInter] using ⟨h1, h2⟩⟩
      · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
        have hx : x ∈ s := hIs (by simp)
        have hy : y ∈ s := hIs (by simp)
        have hz : z ∈ s := hIs (by simp)
        obtain ⟨q, h1, h2, h3⟩ := planar_three_distinct s a b σ hσ hb hH hx hy hz hxy hxz hyz
        refine ⟨q, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter]
        rintro w (rfl | rfl | rfl) <;> assumption
  obtain ⟨q, hq⟩ := key
  refine ⟨q.1, q.2, fun z hz => ?_⟩
  have := Set.mem_iInter₂.mp hq z hz
  simpa [planarSet] using this

end helly

end Laminar
