/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer1Controls
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open OG OG.L1
-- Every certificate decomposition has n-element residual sets; uniformity
-- rules out either nonbasis. This is the full uniform-mutated certificate.
example :
    let s := decoded 3 [5,4,3,2,1,0]
    let t := decoded 3 [5,3,4,1,2,0]
    fPivotP t (0 : Fin 6) = fPivotP s (0 : Fin 6) ∨
    ∃ (K : Finset (Fin 6)) (x y : Fin 6),
      K.card + 2 = 3 ∧ (0 : Fin 6) ≠ x ∧ (0 : Fin 6) ≠ y ∧
      (1 : Fin 6) ≠ x ∧ (1 : Fin 6) ≠ y ∧ x ≠ y ∧
      (0 : Fin 6) ∉ K ∧ (1 : Fin 6) ∉ K ∧ x ∉ K ∧ y ∉ K ∧
      fPivotP t (0 : Fin 6) = insert 0 (insert x K) ∧
      fPivotP s (0 : Fin 6) = insert 0 (insert y K) ∧
      (¬ IsBasis (top 3) (insert 0 (insert 1 K)) ∨ ¬ IsBasis (top 3) (insert x (insert y K))) := by
  decide +kernel
