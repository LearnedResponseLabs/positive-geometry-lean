/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer4.Defs
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer4

theorem total_eq_sum_plucker {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) :
    PG.total (bases n k) (TP.maxMinor X) = ∑ I : Bases n k, plucker X I := by
  classical
  unfold PG.total bases
  rw [Finset.sum_subtype (p := fun I : Finset (Fin n) => I.card = k) _
    (by intro I; simp)]
  apply Finset.sum_congr rfl
  intro I _
  simp only [TP.maxMinor, dif_pos I.property]
  rfl

end CyclicPoint.Layer4
