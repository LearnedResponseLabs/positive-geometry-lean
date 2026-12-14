/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ComplementControls
open OG
example :
    let A : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 2
    plucker (lift A) {0} = plucker (lift A) {1} := by
  dsimp only
  rw [complement_skew_control.1,complement_skew_control.2]
  decide +kernel
