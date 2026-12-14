/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallTileMap

/-! # Laminar, layer 6 (batch 3): replacing a side by three

The stacking step replaces the side `A → B` of the model polygon by `A → C → D → B`, with `C, D` two new corners on
its right. This module collects the facts about the corners and the sides used by the induction. -/

noncomputable section
namespace Laminar

/-- Two vertices `C, D` inserted on the right of the side `A → B`: first `C`, then `D` on the right of `C → B`. -/
structure TwoInsert (V : Set ℝ) (A B C D : ℝ) : Prop where
  side : IsSide V A B
  third : ∃ x ∈ V, x ≠ A ∧ x ≠ B
  c_right : omg A B C < 0
  d_right : omg C B D < 0

namespace TwoInsert
variable {V : Set ℝ} {A B C D : ℝ} (h : TwoInsert V A B C D)
include h

lemma fresh_C : C ∉ V := h.side.fresh h.c_right

lemma side1 : IsSide (insert C V) C B := h.side.split_right h.c_right

lemma fresh_D : D ∉ insert C V := h.side1.fresh h.d_right

lemma ne_CD : C ≠ D := fun e => by have := h.d_right; rw [← e] at this; simp [omg] at this

lemma sideAC1 : IsSide (insert C V) A C := h.side.split_left h.c_right

lemma d_right_AB : omg A B D < 0 := by
  have hA : A ∈ insert C V := Set.mem_insert_of_mem _ h.side.1
  have hAC : A ≠ C := (omg_ne_neg h.c_right).2.1
  have hAB := h.side.2.2.1
  have hv := h.side1.2.2.2 A hA hAC hAB
  have := (omg_split hv h.d_right).2
  have e1 : omg D B A = omg A D B := by rw [omg_cyc D B A, omg_cyc B A D]
  have e2 : omg A D B = - omg A B D := omg_swap A D B
  linarith

lemma a_left : 0 < omg C B A := by
  have hA : A ∈ insert C V := Set.mem_insert_of_mem _ h.side.1
  exact h.side1.2.2.2 A hA (omg_ne_neg h.c_right).2.1 h.side.2.2.1

lemma quad : Quad4 A B C D := ⟨h.c_right, h.d_right_AB, h.a_left, h.d_right⟩

lemma sideAC : IsSide (insert D (insert C V)) A C := by
  have hx : ∃ x ∈ insert C V, x ≠ C ∧ x ≠ B :=
    ⟨A, Set.mem_insert_of_mem _ h.side.1, (omg_ne_neg h.c_right).2.1, h.side.2.2.1⟩
  refine h.side1.insert_old h.d_right hx h.sideAC1 ?_
  rintro ⟨h1, -⟩
  exact (omg_ne_neg h.c_right).2.1 h1

lemma sideCD : IsSide (insert D (insert C V)) C D := h.side1.split_left h.d_right

lemma sideDB : IsSide (insert D (insert C V)) D B := h.side1.split_right h.d_right

lemma old {x y : ℝ} (hxy : IsSide V x y) (hne : ¬ (x = A ∧ y = B)) :
    IsSide (insert D (insert C V)) x y := by
  have h1 : IsSide (insert C V) x y := h.side.insert_old h.c_right h.third hxy hne
  have hx : ∃ x ∈ insert C V, x ≠ C ∧ x ≠ B :=
    ⟨A, Set.mem_insert_of_mem _ h.side.1, (omg_ne_neg h.c_right).2.1, h.side.2.2.1⟩
  refine h.side1.insert_old h.d_right hx h1 ?_
  rintro ⟨h2, -⟩
  exact h.fresh_C (h2 ▸ hxy.1)

lemma cases {x y : ℝ} (hxy : IsSide (insert D (insert C V)) x y) :
    (x = A ∧ y = C) ∨ (x = C ∧ y = D) ∨ (x = D ∧ y = B) ∨ (IsSide V x y ∧ ¬ (x = A ∧ y = B)) := by
  rcases h.side1.insert_cases h.d_right hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · rcases h.side.insert_cases h.c_right h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h3, h4⟩
    · exact absurd ⟨h3, h4⟩ h2
    · exact Or.inr (Or.inr (Or.inr ⟨h3, h4⟩))

lemma hull_eq :
    convexHull ℝ (parab '' insert D (insert C V)) =
      convexHull ℝ (parab '' V) ∪ convexHull ℝ {parab A, parab C, parab B} ∪
        convexHull ℝ {parab C, parab D, parab B} := by
  obtain ⟨l1, l2⟩ := h.side.insert_left h.c_right
  have e1 := hull_insert_eq h.side.1 h.side.2.1 h.side.left_nonneg h.c_right l1 l2
  obtain ⟨m1, m2⟩ := h.side1.insert_left h.d_right
  have e2 := hull_insert_eq (Set.mem_insert _ _) (Set.mem_insert_of_mem _ h.side.2.1)
    h.side1.left_nonneg h.d_right m1 m2
  rw [e2, e1]

end TwoInsert

end Laminar
