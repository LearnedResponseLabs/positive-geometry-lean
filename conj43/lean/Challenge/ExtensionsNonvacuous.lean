/- SPDX-License-Identifier: Apache-2.0 -/
import Conj43.LipschitzDefs

/-! ### Separate witnesses for three extension statements

Each example satisfies all the hypotheses of its own statement, following the examples
`gal512_hypotheses_nonvacuous`
(`Challenge/Conj43.lean`) and `necklace_hypotheses_nonvacuous` (`Challenge/NecklaceEmbedding.lean`). Each hypothesis is
written exactly as the frozen statement writes it, with its own definitions, in the same order:
* `shift_hypotheses_nonvacuous`: those of `elec_shift_eq_ising` (`Challenge/ExtensionsShift.lean`), for every `N ≥ 1`;
* `sandwich_hypotheses_nonvacuous`: those of `sharp_laplacian_sandwich` (`Challenge/ExtensionsSandwich.lean`), on a
  three-label cell, with one extra clause `cycles ≠ []` so that the partition is not empty;
* `lipschitz_hypotheses_nonvacuous`: those of `sharp_strong_monotone` and `sharp_inverse_lipschitz`
  (`Challenge/ExtensionsLipschitz.lean`), on a three-label cell. The eigenvalue hypothesis already forces a crossing
  edge, since `0` is excluded from the set whose least element `lam` is.
Labels are zero-based; on a cell `LooplessBAP 3` the frozen `winding c = n` reads `winding c = 3`. -/

noncomputable section
namespace Conj43

/-- The hypotheses of `elec_shift_eq_ising` hold together for every `N ≥ 1`: some permutation `τ` of the `2N`
boundary labels is an involution without fixed points (a perfect matching). -/
theorem shift_hypotheses_nonvacuous (N : ℕ) (hN : 0 < N) :
    ∃ τ : Equiv.Perm (Fin (2 * N)), (∀ p, τ (τ p) = p) ∧ (∀ p, τ p ≠ p) := by
  sorry

/-- The hypotheses of `sharp_laplacian_sandwich` hold together on a cell with three labels, with a nonempty
winding-one partition. -/
theorem sandwich_hypotheses_nonvacuous :
    ∃ (F : LooplessBAP 3) (cycles : List (List (Fin 3))),
      cycles ≠ [] ∧
      (∀ c ∈ cycles, 3 ≤ c.length ∧ c.Nodup ∧ winding c = 3) ∧
      (cycles.flatMap cycleEdges).Perm (crossEdges F) ∧
      ∃ (θ : Fin 3 → ℝ) (η : ℝ), 0 < η ∧
        (∀ p q, CrossEdge F p q → η ≤ delta θ (p, q)) ∧
        (∀ c ∈ cycles, η ≤ Real.pi / c.length) := by
  sorry

/-- The hypotheses of `sharp_strong_monotone` and `sharp_inverse_lipschitz` hold together on a cell with three
labels: a winding-one partition, an angle margin `η`, the least positive eigenvalue `lam` of the graph Laplacian,
and a convex set `C` of angles with margin `η` containing two points `θ` and `θ'`. -/
theorem lipschitz_hypotheses_nonvacuous :
    ∃ (F : LooplessBAP 3) (cycles : List (List (Fin 3))),
      (∀ c ∈ cycles, 3 ≤ c.length ∧ c.Nodup ∧ winding c = 3) ∧
      (cycles.flatMap cycleEdges).Perm (crossEdges F) ∧
      ∃ η : ℝ, 0 < η ∧ (∀ c ∈ cycles, η ≤ Real.pi / c.length) ∧
      ∃ lam : ℝ, IsLeast {μ : ℝ | μ ∈ spectrum ℝ (graphLaplacian F) ∧ 0 < μ} lam ∧
      ∃ C : Set (Fin 3 → ℝ), Convex ℝ C ∧
        (∀ θ ∈ C, ∀ p q, CrossEdge F p q → η ≤ delta θ (p, q)) ∧
      ∃ θ θ' : Fin 3 → ℝ, θ ∈ C ∧ θ' ∈ C := by
  sorry

end Conj43
