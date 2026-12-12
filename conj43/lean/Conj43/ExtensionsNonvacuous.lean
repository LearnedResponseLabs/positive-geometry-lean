/- SPDX-License-Identifier: Apache-2.0 -/
import Conj43.ExtensionsNonvacuousCell

/-! # Proofs for the group `extensions_nonvacuous`

The frozen statements are `Challenge/ExtensionsNonvacuous.lean`; the witness cell and its facts are in
`Conj43/ExtensionsNonvacuousCell.lean`. -/

noncomputable section
namespace Conj43

open ExtensionsNonvacuous

-- The reversal needs no lower bound on `N` (for `N = 0` both clauses hold vacuously), so `hN`, kept from the frozen
-- statement, is not referenced.
set_option linter.unusedVariables false in
theorem shift_hypotheses_nonvacuous (N : ℕ) (hN : 0 < N) :
    ∃ τ : Equiv.Perm (Fin (2 * N)), (∀ p, τ (τ p) = p) ∧ (∀ p, τ p ≠ p) := by
  refine ⟨Fin.revPerm, fun p => by simp, fun p h => ?_⟩
  have h' := congrArg Fin.val h
  simp only [Fin.revPerm_apply, Fin.val_rev] at h'
  have := p.isLt
  omega

theorem sandwich_hypotheses_nonvacuous :
    ∃ (F : LooplessBAP 3) (cycles : List (List (Fin 3))),
      cycles ≠ [] ∧
      (∀ c ∈ cycles, 3 ≤ c.length ∧ c.Nodup ∧ winding c = 3) ∧
      (cycles.flatMap cycleEdges).Perm (crossEdges F) ∧
      ∃ (θ : Fin 3 → ℝ) (η : ℝ), 0 < η ∧
        (∀ p q, CrossEdge F p q → η ≤ delta θ (p, q)) ∧
        (∀ c ∈ cycles, η ≤ Real.pi / c.length) :=
  ⟨F3, cycles3, by simp [cycles3], cycles3_hc, cycles3_hp, theta3, Real.pi / 3,
    by positivity, theta3_delta, cycles3_eta⟩

theorem lipschitz_hypotheses_nonvacuous :
    ∃ (F : LooplessBAP 3) (cycles : List (List (Fin 3))),
      (∀ c ∈ cycles, 3 ≤ c.length ∧ c.Nodup ∧ winding c = 3) ∧
      (cycles.flatMap cycleEdges).Perm (crossEdges F) ∧
      ∃ η : ℝ, 0 < η ∧ (∀ c ∈ cycles, η ≤ Real.pi / c.length) ∧
      ∃ lam : ℝ, IsLeast {μ : ℝ | μ ∈ spectrum ℝ (graphLaplacian F) ∧ 0 < μ} lam ∧
      ∃ C : Set (Fin 3 → ℝ), Convex ℝ C ∧
        (∀ θ ∈ C, ∀ p q, CrossEdge F p q → η ≤ delta θ (p, q)) ∧
      ∃ θ θ' : Fin 3 → ℝ, θ ∈ C ∧ θ' ∈ C :=
  ⟨F3, cycles3, cycles3_hc, cycles3_hp, Real.pi / 3, by positivity, cycles3_eta, 3, lam_F3,
    {theta3}, convex_singleton theta3,
    fun θ hθ => (Set.mem_singleton_iff.mp hθ) ▸ theta3_delta,
    theta3, theta3, rfl, rfl⟩

end Conj43
