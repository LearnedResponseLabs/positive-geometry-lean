/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallInsert

/-! # Laminar, layer 6 (batch 3): the sides of a parabola polygon

A side of the polygon with corners at the parameters `V` is a directed pair `t → t'` with every other corner on
its left. Inserting a corner on the right of a side `A → B` replaces that side by `A → s` and `s → B`, and leaves
every other side alone. -/

noncomputable section
namespace Laminar

/-- `t → t'` is a directed side of the polygon with corners `V`: every other corner is on its left. -/
def IsSide (V : Set ℝ) (t t' : ℝ) : Prop :=
  t ∈ V ∧ t' ∈ V ∧ t ≠ t' ∧ ∀ x ∈ V, x ≠ t → x ≠ t' → 0 < omg t t' x

lemma IsSide.left_nonneg {V : Set ℝ} {A B : ℝ} (h : IsSide V A B) : ∀ v ∈ V, 0 ≤ omg A B v := by
  intro v hv
  by_cases hA : v = A
  · subst hA; simp [omg]
  by_cases hB : v = B
  · subst hB; simp [omg]
  exact (h.2.2.2 v hv hA hB).le

lemma exists_right {A B : ℝ} (hAB : A ≠ B) : ∃ s, omg A B s < 0 := by
  rcases lt_or_gt_of_ne hAB with h | h
  · refine ⟨(A + B) / 2, ?_⟩
    unfold omg
    have : 0 < B - A := by linarith
    nlinarith [mul_pos this this, mul_pos (mul_pos this this) this]
  · refine ⟨A + 1, ?_⟩
    unfold omg
    have h1 : B - A < 0 := by linarith
    have h2 : 0 < A + 1 - B := by linarith
    nlinarith [mul_neg_of_neg_of_pos h1 h2]

lemma IsSide.fresh {V : Set ℝ} {A B s : ℝ} (h : IsSide V A B) (hs : omg A B s < 0) : s ∉ V := by
  intro hsV
  have hA : s ≠ A := by rintro rfl; simp [omg] at hs
  have hB : s ≠ B := by rintro rfl; simp [omg] at hs
  linarith [h.2.2.2 s hsV hA hB]

/-- The corners left of the side after inserting `s` on its right. -/
lemma IsSide.insert_left {V : Set ℝ} {A B s : ℝ} (h : IsSide V A B) (hs : omg A B s < 0) :
    (∀ v ∈ V, 0 ≤ omg A s v) ∧ (∀ v ∈ V, 0 ≤ omg s B v) := by
  constructor <;> intro v hv
  · by_cases hA : v = A
    · rw [hA]; simp [omg]
    by_cases hB : v = B
    · rw [hB, omg_swap]; linarith
    exact (omg_split (h.2.2.2 v hv hA hB) hs).1.le
  · by_cases hA : v = A
    · rw [hA, ← omg_cyc, omg_swap]; linarith
    by_cases hB : v = B
    · rw [hB]; simp [omg]
    exact (omg_split (h.2.2.2 v hv hA hB) hs).2.le

lemma omg_ne_zero_of {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : omg a b c ≠ 0 := by
  unfold omg
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm)) (sub_ne_zero.mpr hbc.symm)

lemma IsSide.split_left {V : Set ℝ} {A B s : ℝ} (h : IsSide V A B) (hs : omg A B s < 0) :
    IsSide (insert s V) A s := by
  have hsV := h.fresh hs
  have hsA : s ≠ A := by rintro rfl; simp [omg] at hs
  refine ⟨Set.mem_insert_of_mem _ h.1, Set.mem_insert _ _, hsA.symm, ?_⟩
  intro x hx hxA hxs
  have hxV : x ∈ V := (Set.mem_insert_iff.mp hx).resolve_left hxs
  by_cases hxB : x = B
  · rw [hxB, omg_swap]; linarith
  · exact (omg_split (h.2.2.2 x hxV hxA hxB) hs).1

lemma IsSide.split_right {V : Set ℝ} {A B s : ℝ} (h : IsSide V A B) (hs : omg A B s < 0) :
    IsSide (insert s V) s B := by
  have hsV := h.fresh hs
  have hsB : s ≠ B := by rintro rfl; simp [omg] at hs
  refine ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ h.2.1, hsB, ?_⟩
  intro x hx hxs hxB
  have hxV : x ∈ V := (Set.mem_insert_iff.mp hx).resolve_left hxs
  by_cases hxA : x = A
  · rw [hxA, ← omg_cyc, omg_swap]; linarith
  · exact (omg_split (h.2.2.2 x hxV hxA hxB) hs).2

/-- The other sides survive the insertion. -/
lemma IsSide.insert_old {V : Set ℝ} {A B s e e' : ℝ} (h : IsSide V A B) (hs : omg A B s < 0)
    (hx : ∃ x ∈ V, x ≠ A ∧ x ≠ B) (he : IsSide V e e') (hne : ¬ (e = A ∧ e' = B)) :
    IsSide (insert s V) e e' := by
  have hsV : s ∉ V := h.fresh hs
  refine ⟨Set.mem_insert_of_mem _ he.1, Set.mem_insert_of_mem _ he.2.1, he.2.2.1, ?_⟩
  intro x hx' hxe hxe'
  rcases Set.mem_insert_iff.mp hx' with rfl | hxV
  · -- x = s
    obtain ⟨hAV, hBV, hAB, hS⟩ := h
    obtain ⟨heV, he'V, hee', hS'⟩ := he
    have hne0 : omg e e' x ≠ 0 := omg_ne_zero_of hee' hxe.symm hxe'.symm
    by_contra hneg
    have hlt : omg e e' x < 0 := lt_of_le_of_ne (not_lt.mp hneg) hne0
    by_cases h1 : e = A
    · have h2 : e' ≠ B := fun h2 => hne ⟨h1, h2⟩
      have f1 := hS' B hBV (by rw [h1]; exact hAB.symm) (Ne.symm h2)
      have f2 := hS e' he'V (by rw [← h1]; exact hee'.symm) h2
      rw [h1] at f1
      linarith [omg_swap A e' B]
    by_cases h2 : e = B
    · by_cases h3 : e' = A
      · obtain ⟨y, hyV, hyA, hyB⟩ := hx
        have f1 := hS y hyV hyA hyB
        have f2 := hS' y hyV (by rw [h2]; exact hyB) (by rw [h3]; exact hyA)
        rw [h2, h3] at f2
        linarith [omg_swap_left A B y]
      · have f1 := hS' A hAV (by rw [h2]; exact hAB) (Ne.symm h3)
        have f2 := (omg_split f1 hlt).1
        rw [h2] at f2
        linarith [omg_cyc A B x]
    · by_cases h3 : e' = A
      · have f1 := hS' B hBV (Ne.symm h2) (by rw [h3]; exact hAB.symm)
        have f2 := (omg_split f1 hlt).2
        rw [h3] at f2
        linarith [omg_cyc x A B]
      by_cases h4 : e' = B
      · have f1 := hS' A hAV (Ne.symm h1) (by rw [h4]; exact hAB)
        have f2 := hS e heV h1 h2
        rw [h4] at f1
        linarith [omg_cyc e B A, omg_cyc B A e, omg_swap A B e]
      · have f1 := hS' A hAV (Ne.symm h1) (Ne.symm h3)
        have f2 := (omg_split f1 hlt).1
        have f3 := (omg_split (hS e heV h1 h2) hs).1
        linarith [omg_cyc A x e, omg_swap_left x e A]
  · exact he.2.2.2 x hxV hxe hxe'

/-- Every side after the insertion is an old side or one of the two new ones. -/
lemma IsSide.insert_cases {V : Set ℝ} {A B s e e' : ℝ} (h : IsSide V A B) (hs : omg A B s < 0)
    (he : IsSide (insert s V) e e') :
    (e = A ∧ e' = s) ∨ (e = s ∧ e' = B) ∨ (IsSide V e e' ∧ ¬ (e = A ∧ e' = B)) := by
  have hsV : s ∉ V := h.fresh hs
  obtain ⟨hAV, hBV, hAB, hS⟩ := h
  have hsA : s ≠ A := by rintro rfl; simp [omg] at hs
  have hsB : s ≠ B := by rintro rfl; simp [omg] at hs
  by_cases h1 : e = s
  · right; left
    refine ⟨h1, ?_⟩
    by_contra h2
    have hAs : IsSide (insert s V) s B := IsSide.split_right ⟨hAV, hBV, hAB, hS⟩ hs
    have e'V : e' ∈ V := by
      rcases Set.mem_insert_iff.mp he.2.1 with h | h
      · exact absurd (h1.trans h.symm) he.2.2.1
      · exact h
    have f1 := he.2.2.2 B (Set.mem_insert_of_mem _ hBV) (by rw [h1]; exact hsB.symm) (Ne.symm h2)
    have f2 := hAs.2.2.2 e' (Set.mem_insert_of_mem _ e'V) (by rw [← h1]; exact he.2.2.1.symm) h2
    rw [h1] at f1
    linarith [omg_swap s e' B]
  by_cases h2 : e' = s
  · left
    refine ⟨?_, h2⟩
    by_contra h3
    have hAs : IsSide (insert s V) A s := IsSide.split_left ⟨hAV, hBV, hAB, hS⟩ hs
    have eV : e ∈ V := by
      rcases Set.mem_insert_iff.mp he.1 with h | h
      · exact absurd h h1
      · exact h
    have f1 := he.2.2.2 A (Set.mem_insert_of_mem _ hAV) (Ne.symm h3) (by rw [h2]; exact hsA.symm)
    have f2 := hAs.2.2.2 e (Set.mem_insert_of_mem _ eV) h3 (by rw [← h2]; exact he.2.2.1)
    rw [h2] at f1
    linarith [omg_cyc A s e, omg_swap_left s e A]
  · right; right
    have eV : e ∈ V := (Set.mem_insert_iff.mp he.1).resolve_left h1
    have e'V : e' ∈ V := (Set.mem_insert_iff.mp he.2.1).resolve_left h2
    refine ⟨⟨eV, e'V, he.2.2.1, fun x hx hxe hxe' => he.2.2.2 x (Set.mem_insert_of_mem _ hx) hxe hxe'⟩, ?_⟩
    rintro ⟨rfl, rfl⟩
    have := he.2.2.2 s (Set.mem_insert _ _) hsA hsB
    linarith

end Laminar
