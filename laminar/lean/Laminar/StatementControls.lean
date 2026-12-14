/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.GeneralPositionFixtures
noncomputable section
open scoped Matrix
namespace Laminar.Fixtures
open Laminar

theorem zero_plus_control :
    var ![(0 : SignType), 1] = 0 ∧ maxVar ![(0 : SignType), 1] = 1 ∧
      ∀ v ∈ Submodule.span ℝ {(![1, 1] : Fin 2 → ℝ)}, (fun i => SignType.sign (v i)) ≠ ![0, 1] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro v hv he
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
  rw [h0] at h1
  exact zero_ne_one h1

lemma master_derivative {x : ℝ} (hx : x ≠ 0) (hx1 : x - 1 ≠ 0) :
    deriv (fun x : ℝ => Real.log |x| - 2 * Real.log |x - 1|) x = 1/x - 2/(x-1) := by
  simp only [Real.log_abs]
  have h := (Real.hasDerivAt_log hx).sub
    (((Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).sub_const 1)).const_mul 2)
  simpa only [Pi.sub_def, Function.comp_apply, id_eq, mul_one, one_mul, one_div, div_eq_mul_inv] using h.deriv

theorem mixed_weights_control :
    deriv (fun x : ℝ => Real.log |x| - 2 * Real.log |x - 1|) (-1) = 0 ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (fun x : ℝ => Real.log |x| - 2 * Real.log |x - 1|) x ≠ 0 := by
  constructor
  · rw [master_derivative (by norm_num) (by norm_num)]
    norm_num
  · intro x hx
    rw [master_derivative (ne_of_gt hx.1) (by linarith [hx.2])]
    have hp : 0 < 1 / x := one_div_pos.mpr hx.1
    have hn : 2 / (x-1) < 0 := div_neg_of_pos_of_neg (by norm_num) (by linarith [hx.2])
    linarith

theorem empty_family_control (X : Config 6 3) (P : Finset (Fin 6) → Prop) :
    (∀ t ∈ (∅ : Finset (Finset (Fin 6))), P t) ∧
      (⋃ t ∈ (∅ : Finset (Finset (Fin 6))), convexHull ℝ (X '' (t : Set (Fin 6)))) ≠ hull X := by
  constructor
  · simp
  · have he0 : (⋃ t ∈ (∅ : Finset (Finset (Fin 6))), convexHull ℝ (X '' (t : Set (Fin 6)))) = ∅ := by simp
    rw [he0]
    intro he
    have hm : X 0 ∈ hull X := subset_convexHull ℝ _ (Set.mem_range_self 0)
    rw [← he] at hm
    exact hm

theorem interval_feasible_iff (lo hi : Finset ℝ) :
    (∃ t ∈ Set.Ioo (0 : ℝ) 1, (∀ a ∈ lo, a < t) ∧ ∀ b ∈ hi, t < b) ↔
      (∀ a ∈ lo, a < 1) ∧ (∀ b ∈ hi, 0 < b) ∧ ∀ a ∈ lo, ∀ b ∈ hi, a < b := by
  classical
  constructor
  · rintro ⟨t,ht,hlo,hhi⟩
    exact ⟨fun a ha => (hlo a ha).trans ht.2, fun b hb => ht.1.trans (hhi b hb),
      fun a ha b hb => (hlo a ha).trans (hhi b hb)⟩
  · rintro ⟨hlo,hhi,hcross⟩
    let l := insert 0 lo
    let u := insert 1 hi
    have hl : l.Nonempty := Finset.insert_nonempty _ _
    have hu : u.Nonempty := Finset.insert_nonempty _ _
    have hlt : l.max' hl < u.min' hu := by
      have hm := l.max'_mem hl
      have hn := u.min'_mem hu
      rcases Finset.mem_insert.mp hm with hm | hm <;> rcases Finset.mem_insert.mp hn with hn | hn
      · rw [hm,hn]; norm_num
      · rw [hm]; exact hhi _ hn
      · rw [hn]; exact hlo _ hm
      · exact hcross _ hm _ hn
    obtain ⟨t,hlt,hut⟩ := exists_between hlt
    refine ⟨t, ⟨?_,?_⟩, ?_, ?_⟩
    · exact (Finset.le_max' l 0 (by simp [l])).trans_lt hlt
    · exact hut.trans_le (Finset.min'_le u 1 (by simp [u]))
    · intro a ha
      exact (Finset.le_max' l a (by simp [l,ha])).trans_lt hlt
    · intro b hb
      exact hut.trans_le (Finset.min'_le u b (by simp [u,hb]))

theorem interval_controls :
    (¬ ∃ t ∈ Set.Ioo (0 : ℝ) 1, (∀ a ∈ ({3/4} : Finset ℝ), a < t) ∧ ∀ b ∈ ({1/4} : Finset ℝ), t < b) ∧
      ¬ ∃ t ∈ Set.Ioo (0 : ℝ) 1, (∀ a ∈ ({1/2} : Finset ℝ), a < t) ∧ ∀ b ∈ ({1/2} : Finset ℝ), t < b := by
  constructor <;> rw [interval_feasible_iff] <;> norm_num
end Laminar.Fixtures
