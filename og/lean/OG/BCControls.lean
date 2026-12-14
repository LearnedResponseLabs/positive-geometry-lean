/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer1Controls
set_option backward.isDefEq.respectTransparency false
namespace OG
local instance bcControlDecidableResolves {N : ℕ} (s t : Matching N) : Decidable (Resolves s t) := by
  unfold Resolves; infer_instance
local instance bcControlDecidableCovers {N : ℕ} (s t : Matching N) : Decidable (Covers s t) := by
  unfold Covers; infer_instance
local instance bcControlDecidableLiftable {N : ℕ} (t : Matching N) (i : Fin (2*N)) : Decidable (liftable t i) := by
  unfold liftable; infer_instance
/-- The upper liftability hypothesis is essential even at a rank-two cover. -/
theorem bc_upper_liftable_control :
    let s := L1.decoded 2 [3,2,1,0]
    Covers s (top 2) ∧ liftable s (0 : Fin 4) ∧
      ¬ liftable (top 2) (0 : Fin 4) ∧ IsBasis (top 2) (fPivotQ s (0 : Fin 4)) := by
  decide +kernel
/-- The certificate must allow either residual factor to vanish. -/
theorem sync_residual_branch_control :
    IsBasis (exchange (L1.decoded 3 [5,3,4,1,2,0]) (0 : Fin 6)) {0,1,2} ∧
    ¬ IsBasis (exchange (L1.decoded 3 [5,3,4,1,2,0]) (0 : Fin 6)) {2,3,4} ∧
    ¬ IsBasis (exchange (L1.decoded 3 [5,3,4,1,2,0]) (4 : Fin 6)) {0,4,5} ∧
    IsBasis (exchange (L1.decoded 3 [5,3,4,1,2,0]) (4 : Fin 6)) {0,1,2} := by
  decide +kernel

theorem bc_chart_scaled_control :
    let s := L1.decoded 3 [5,4,3,2,1,0]
    let t := L1.decoded 3 [5,3,4,1,2,0]
    let X : Matrix (Fin 3) (Fin 6) ℤ :=
      ![![2,1,1,1,1,1], ![2,2,3,4,5,6], ![2,4,9,16,25,36]]
    Covers s t ∧ liftable s (0 : Fin 6) ∧ liftable t (0 : Fin 6) ∧
      TP.maxMinor X (fPivotQ t (0 : Fin 6)) * TP.maxMinor X (fPivotP s (0 : Fin 6)) = 64 ∧
      TP.maxMinor X (fPivotP t (0 : Fin 6)) * TP.maxMinor X (fPivotQ s (0 : Fin 6)) = 72 := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have hQ : fPivotQ (L1.decoded 3 [5,3,4,1,2,0]) (0 : Fin 6) = {1,2,3} := by decide +kernel
    have hP : fPivotP (L1.decoded 3 [5,4,3,2,1,0]) (0 : Fin 6) = {0,2,4} := by decide +kernel
    rw [hQ, hP]
    rw [L1.triple_minor _ (show (1 : Fin 6) < 2 by decide) (show (2 : Fin 6) < 3 by decide),
      L1.triple_minor _ (show (0 : Fin 6) < 2 by decide) (show (2 : Fin 6) < 4 by decide)]
    decide +kernel
  · have hP : fPivotP (L1.decoded 3 [5,3,4,1,2,0]) (0 : Fin 6) = {0,2,3} := by decide +kernel
    have hQ : fPivotQ (L1.decoded 3 [5,4,3,2,1,0]) (0 : Fin 6) = {1,2,4} := by decide +kernel
    rw [hP, hQ]
    rw [L1.triple_minor _ (show (0 : Fin 6) < 2 by decide) (show (2 : Fin 6) < 3 by decide),
      L1.triple_minor _ (show (1 : Fin 6) < 2 by decide) (show (2 : Fin 6) < 4 by decide)]
    decide +kernel
end OG
#print axioms OG.bc_upper_liftable_control
