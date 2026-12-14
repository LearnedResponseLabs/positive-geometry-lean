/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenCapExtension
noncomputable section
open Classical
namespace Laminar
variable {k : ℕ}

lemma frozen_affine_line (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin k → ℝ) (t : ℝ) :
    g ((1-t) • x + t • y) = (1-t) * g x + t * g y := by
  rw [g.decomp]
  simp only [Pi.add_apply, map_add, map_smul, smul_eq_mul]
  ring

lemma frozen_open_line {U : Set (Fin k → ℝ)} (hU : IsOpen U) {x : Fin k → ℝ}
    (hx : x ∈ U) (y : Fin k → ℝ) : ∃ t : ℝ, 0 < t ∧ (1-t) • x + t • y ∈ U := by
  have hc : Continuous (fun t : ℝ => (1-t) • x + t • y) := by fun_prop
  have ho := hU.preimage hc
  have hz : (0 : ℝ) ∈ (fun t : ℝ => (1-t) • x + t • y) ⁻¹' U := by simpa using hx
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho 0 hz
  refine ⟨ε/2, by positivity, hb ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε / 2)]
  linarith

lemma frozen_open_avoid_one {U : Set (Fin k → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hg : ∃ y, g y ≠ 0) :
    (U ∩ {y | g y ≠ 0}).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  by_cases hgx : g x = 0
  · obtain ⟨y, hy⟩ := hg
    obtain ⟨t, ht, htu⟩ := frozen_open_line hU hx y
    refine ⟨(1-t) • x + t • y, htu, ?_⟩
    change g ((1-t) • x + t • y) ≠ 0
    rw [frozen_affine_line, hgx, mul_zero, zero_add]
    exact mul_ne_zero ht.ne' hy
  · exact ⟨x, hx, hgx⟩

lemma frozen_open_avoid_finite {U : Set (Fin k → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (forms : Finset ((Fin k → ℝ) →ᵃ[ℝ] ℝ))
    (hg : ∀ g ∈ forms, ∃ y, g y ≠ 0) :
    ∃ y ∈ U, ∀ g ∈ forms, g y ≠ 0 := by
  induction forms using Finset.induction_on generalizing U with
  | empty => obtain ⟨y,hy⟩ := hne; exact ⟨y,hy,by simp⟩
  | @insert g forms hnot ih =>
    have hgn : IsOpen {y : Fin k → ℝ | g y ≠ 0} := isOpen_ne.preimage g.continuous_of_finiteDimensional
    obtain ⟨y, hy, hforms⟩ := ih (hU.inter hgn)
      (frozen_open_avoid_one hU hne g (hg g (Finset.mem_insert_self _ _)))
      (fun f hf => hg f (Finset.mem_insert_of_mem hf))
    refine ⟨y,hy.1,?_⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact hy.2
    · exact hforms f hf

end Laminar
