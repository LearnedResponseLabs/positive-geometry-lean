/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar
noncomputable section
set_option maxRecDepth 16384
open scoped Matrix
namespace Laminar.Verification
open Laminar.Fixtures

/-- Negating just the first cofactor breaks even the constant coordinate of the relation. -/
theorem flipped_circuit_sum :
    (∑ i : Fin 5, if i = 0 then -circuitCoeff moment6 first5 i else circuitCoeff moment6 first5 i) = -24 := by
  simp only [moment6_circuit]
  norm_num [Fin.sum_univ_succ]

/-- A continuous path changes orientation sign when nonvanishing is removed. -/
def crossingMotion (t : ℝ) : Config 2 1 := ![![0], ![2*t-1]]

theorem dropped_nonvanishing :
    Continuous crossingMotion ∧
    orient (crossingMotion 0) id = -1 ∧ orient (crossingMotion 1) id = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> dsimp [crossingMotion] <;> fun_prop
  all_goals
    unfold orient homog
    rw [Matrix.det_fin_two]
    norm_num [crossingMotion]

/-- Ordinary variation cannot replace maximum variation when zeros occur. -/
theorem ordinary_not_maximum :
    var ![(0 : SignType),1] = 0 ∧ maxVar ![(0 : SignType),1] = 1 :=
  ⟨zero_plus_control.1, zero_plus_control.2.1⟩

/-- Replacing strict inequalities by weak inequalities admits the forbidden tie. -/
theorem weak_interval_tie :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      (∀ a ∈ ({1/2} : Finset ℝ), a ≤ t) ∧ ∀ b ∈ ({1/2} : Finset ℝ), t ≤ b := by
  refine ⟨1/2, ?_, ?_, ?_⟩ <;> norm_num

/-- Weak separation admits the zero function despite the strict circuit obstruction. -/
theorem weak_separation_zero :
    (∃ (a : Fin 3 → ℝ) (b : ℝ), ∀ i,
      (colourAB i = true → 0 ≤ a ⬝ᵥ fillA i + b) ∧
      (colourAB i = false → a ⬝ᵥ fillA i + b ≤ 0)) ∧ ¬ Separable fillA colourAB := by
  refine ⟨⟨0,0,?_⟩,fillA_blocked⟩
  simp

#print axioms flipped_circuit_sum
#print axioms dropped_nonvanishing
#print axioms ordinary_not_maximum
#print axioms weak_interval_tie
#print axioms weak_separation_zero
end Laminar.Verification
