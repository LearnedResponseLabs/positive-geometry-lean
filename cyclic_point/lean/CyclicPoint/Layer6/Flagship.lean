/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Positivity
noncomputable section
namespace CyclicPoint.Layer6

theorem flagship {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    PositiveMaximal (karp k n) ∧ part (karp k n) = cyclicValue k n ∧
    ∀ X : Matrix (Fin k) (Fin n) ℝ, PositiveMaximal X → part X ≤ cyclicValue k n ∧
      (part X = cyclicValue k n ↔ SamePlane X (karp k n)) := by
  refine ⟨karp_positive hk hkn, karp_part hk hkn, ?_⟩
  intro X hX
  exact signed_max hk hkn X (Layer5.positive_fullRank X hkn hX)
end CyclicPoint.Layer6
