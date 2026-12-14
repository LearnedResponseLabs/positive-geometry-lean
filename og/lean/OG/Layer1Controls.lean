/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer1Defs
import OG.Uniform
import OG.PluckerThree
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OG
open L1
local instance {N : ℕ} (s t : Matching N) : Decidable (Resolves s t) := by
  unfold Resolves; infer_instance
local instance {N : ℕ} (s t : Matching N) : Decidable (Covers s t) := by
  unfold Covers; infer_instance
local instance {N : ℕ} (t : Matching N) (i : Fin (2*N)) : Decidable (liftable t i) := by
  unfold liftable; infer_instance
local instance {N : ℕ} (t : Matching N) (i : Fin (2*N)) : Decidable (stateB t i) := by
  unfold stateB; infer_instance

/-- Finite regression for the failed criterion (P), on the original IsBasis. -/
theorem P_refutation :
    Covers L1.pRho L1.pTau ∧
    liftable L1.pRho (5 : Fin 12) ∧ liftable L1.pTau (5 : Fin 12) ∧
    liftable L1.pRho (11 : Fin 12) ∧ liftable L1.pTau (11 : Fin 12) ∧
    ¬ IsBasis L1.pRho (fPivotP L1.pTau (5 : Fin 12)) ∧
    ¬ IsBasis L1.pRho (fPivotP L1.pTau (11 : Fin 12)) := by
  decide +kernel

/-- The cover hypothesis cannot be weakened to comparability. -/
theorem nonbasis_comparability_control :
    let s := L1.decoded 3 [5,4,3,2,1,0]
    let t := L1.decoded 3 [3,5,4,0,2,1]
    UncrossLE s t ∧ ¬ Covers s t ∧ liftable s (1 : Fin 6) ∧
      liftable t (1 : Fin 6) ∧ IsBasis t (fPivotQ s (1 : Fin 6)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · let m := L1.decoded 3 [5,3,4,1,2,0]
    exact (Relation.ReflTransGen.single (show Resolves (L1.decoded 3 [5,4,3,2,1,0]) m from by decide +kernel)).trans
      (Relation.ReflTransGen.single (show Resolves m (L1.decoded 3 [3,5,4,0,2,1]) from by decide +kernel))
  · decide +kernel

theorem forced_pivot_stateB_control :
    stateB (top 2) (0 : Fin 4) ∧ IsBasis (top 2) (fPivotQ (top 2) (0 : Fin 4)) := by
  decide +kernel

/-- At a genuine cover, distinct P pivots defeat the uniform certificate:
    every candidate residual n-set is a basis of the top matching. -/
theorem sync_uniform_control :
    let s := L1.decoded 3 [5,4,3,2,1,0]
    let t := L1.decoded 3 [5,3,4,1,2,0]
    Covers s t ∧ liftable s (0 : Fin 6) ∧ liftable t (0 : Fin 6) ∧
      fPivotP t (0 : Fin 6) ≠ fPivotP s (0 : Fin 6) ∧
      (∀ I : Finset (Fin 6), I.card = 3 → IsBasis (top 3) I) := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro I hI
  exact OG.top_uniform 3 ⟨I, hI⟩

/-- The middle-minus-sign mutant fails with value 8. -/
theorem plucker_sign_control :
    let X : Matrix (Fin 2) (Fin 4) ℤ := ![![1,1,1,1], ![1,2,3,4]]
    TP.maxMinor X {0,1} * TP.maxMinor X {2,3} +
    TP.maxMinor X {0,2} * TP.maxMinor X {1,3} +
    TP.maxMinor X {0,3} * TP.maxMinor X {1,2} = 8 := by
  dsimp only
  rw [L1.pair_minor _ (show (0 : Fin 4) < 1 by decide),
    L1.pair_minor _ (show (2 : Fin 4) < 3 by decide),
    L1.pair_minor _ (show (0 : Fin 4) < 2 by decide),
    L1.pair_minor _ (show (1 : Fin 4) < 3 by decide),
    L1.pair_minor _ (show (0 : Fin 4) < 3 by decide),
    L1.pair_minor _ (show (1 : Fin 4) < 2 by decide)]
  decide +kernel

/-- No nonbasis-vanishing hypothesis: the two products are 32 and 36. -/
theorem bc_chart_unconstrained_control :
    let s := L1.decoded 3 [5,4,3,2,1,0]
    let t := L1.decoded 3 [5,3,4,1,2,0]
    let X : Matrix (Fin 3) (Fin 6) ℤ :=
      ![![1,1,1,1,1,1], ![1,2,3,4,5,6], ![1,4,9,16,25,36]]
    Covers s t ∧ liftable s (0 : Fin 6) ∧ liftable t (0 : Fin 6) ∧
      TP.maxMinor X (fPivotQ t (0 : Fin 6)) * TP.maxMinor X (fPivotP s (0 : Fin 6)) = 32 ∧
      TP.maxMinor X (fPivotP t (0 : Fin 6)) * TP.maxMinor X (fPivotQ s (0 : Fin 6)) = 36 := by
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
#print axioms OG.P_refutation
#print axioms OG.nonbasis_comparability_control
#print axioms OG.bc_chart_unconstrained_control
