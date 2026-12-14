/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenOnePoint
import Laminar.FrozenFixtures
import Laminar.StackFixtureProofs
noncomputable section
open Classical
@[simp] lemma frozen_vec_val5 {α : Type*} {m : ℕ} (x : α) (u : Fin (m.succ.succ.succ.succ.succ) → α) :
    Matrix.vecCons x u (5 : Fin (m.succ.succ.succ.succ.succ.succ)) = u (4 : Fin (m.succ.succ.succ.succ.succ)) := rfl

@[simp] lemma frozen_vec_val6 {α : Type*} {m : ℕ} (x : α) (u : Fin (m.succ.succ.succ.succ.succ.succ) → α) :
    Matrix.vecCons x u (6 : Fin (m.succ.succ.succ.succ.succ.succ.succ)) = u (5 : Fin (m.succ.succ.succ.succ.succ.succ)) := rfl

@[simp] lemma frozen_vec_val7 {α : Type*} {m : ℕ} (x : α) (u : Fin (m.succ.succ.succ.succ.succ.succ.succ) → α) :
    Matrix.vecCons x u (7 : Fin (m.succ.succ.succ.succ.succ.succ.succ.succ)) = u (6 : Fin (m.succ.succ.succ.succ.succ.succ.succ)) := rfl

@[simp] lemma frozen_vec_val8 {α : Type*} {m : ℕ} (x : α) (u : Fin (m.succ.succ.succ.succ.succ.succ.succ.succ) → α) :
    Matrix.vecCons x u (8 : Fin (m.succ.succ.succ.succ.succ.succ.succ.succ.succ)) = u (7 : Fin (m.succ.succ.succ.succ.succ.succ.succ.succ)) := rfl

@[simp] lemma frozen_vec_val9 {α : Type*} {m : ℕ} (x : α) (u : Fin (m.succ.succ.succ.succ.succ.succ.succ.succ.succ) → α) :
    Matrix.vecCons x u (9 : Fin (m.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ)) = u (8 : Fin (m.succ.succ.succ.succ.succ.succ.succ.succ.succ)) := rfl

namespace Laminar
open Laminar.SeparatorFixtures
variable {n : ℕ}

/-- Three nonnegative affine coordinates certify a triangular section. -/
lemma frozen_section3 (X : Config n 3) (C : Finset (Fin n)) (a b c : Fin n)
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (g u v w : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ)
    (hz : ∀ i ∈ ({a,b,c} : Finset (Fin n)), g (X i) = 0)
    (hu : ∀ i ∈ C, 0 ≤ u (X i)) (hv : ∀ i ∈ C, 0 ≤ v (X i)) (hw : ∀ i ∈ C, 0 ≤ w (X i))
    (hsum : ∀ y, g y = 0 → u y + v y + w y = 1)
    (hcoord : ∀ y, g y = 0 → y = u y • X a + v y • X b + w y • X c) :
    convexHull ℝ (X '' (C : Set (Fin n))) ∩ {y | g y = 0} =
      convexHull ℝ (X '' (↑({a,b,c} : Finset (Fin n)) : Set (Fin n))) := by
  apply Set.Subset.antisymm
  · rintro y ⟨hy, hgy⟩
    have hh := triple_mem_hull X {a,b,c} a b c (by simp) (by simp) (by simp)
      (u y) (v y) (w y) (hull_nonneg_form X C u hu y hy) (hull_nonneg_form X C v hv y hy)
      (hull_nonneg_form X C w hw y hy) (hsum y hgy)
    rwa [← hcoord y hgy] at hh
  · intro y hy
    refine ⟨labels_hull_mono X ?_ hy, hull_form_zero X _ g hz y hy⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption

/-- Avoidance of a facet containing two strict signs is impossible. -/
lemma frozen_signs_blocked (X : Config n 3) {C τ F : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} {g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g) (hF : F ∈ inh) {a b : Fin n} (ha : a ∈ F) (hb : b ∈ F)
    (hga : 0 < g (X a)) (hgb : g (X b) < 0) : False := by
  rcases frozen_avoids_pair X hw hga hgb F hF with h | h
  · exact h ha
  · exact h hb

lemma frozen_two_blockers_zero (X : Config n 3) {C τ F G : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} {g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g) (hF : F ∈ inh) (hG : G ∈ inh) {a b q : Fin n}
    (ha : a ∈ F) (hqF : q ∈ F) (hb : b ∈ G) (hqG : q ∈ G)
    (hga : 0 < g (X a)) (hgb : g (X b) < 0) : g (X q) = 0 := by
  apply le_antisymm
  · by_contra hn
    exact frozen_signs_blocked X hw hG hqG hb (lt_of_not_ge hn) hgb
  · by_contra hn
    exact frozen_signs_blocked X hw hF ha hqF hga (lt_of_not_ge hn)

end Laminar
