-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.InitialLaw.Observations

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LuceCycles.TwoPaths.InitialLaw

/-- Average the conditional matching law of Lemma 10.1(a) on each deadline fibre. -/
theorem average_deadline_law : DeadlineFibresOf := by
  intro hd n arr d hn hs b π
  let μ := deadlineLaw n arr d
  let X := (deadlineObservation : DeadlineSample n → Clocks n × Clocks n)
  let Y := fun tx : DeadlineSample n => rankMap tx.1
  let T := {obs : Clocks n × Clocks n | observationCounts obs = b}
  let S := {σ : Equiv.Perm (Fin n) | respectsDeadlines (fun i => (b i).val) σ}
  have hT : MeasurableSet T := measurable_observationCounts (measurableSet_singleton b)
  have hXT : MeasurableSet (X ⁻¹' T) := measurable_observation hT
  have hLaw : ∀ᵐ tx ∂μ, conditionalLaw μ Y X tx =
      uniformOn {σ | respectsDeadlines (deadlinesFrom (X tx)) σ} := (hd n arr d hn hs).1
  have hFibre : X ⁻¹' T = {tx | finiteDeadlines tx = b} := by
    ext tx
    exact (congrArg (· = b) (finiteDeadlines_eq_observationCounts tx)).symm.to_iff
  have hConst : (fun tx => condDistrib Y X μ (X tx) {π}) =ᵐ[μ.restrict (X ⁻¹' T)]
      fun _ => uniformOn S {π} := by
    apply (ae_restrict_iff' hXT).2
    filter_upwards [hLaw] with tx htx hmem
    change conditionalLaw μ Y X tx {π} = uniformOn S {π}
    have hb : observationCounts (X tx) = b := hmem
    have hCounts : deadlinesFrom (X tx) = fun i => (b i).val :=
      congrArg (fun r i => (r i).val) hb
    rw [htx, hCounts]
  have hIntegral :=
    setLIntegral_preimage_condDistrib (μ := μ) (X := X) (Y := Y)
      measurable_observation measurable_rank.aemeasurable (measurableSet_singleton π) hT
  rw [lintegral_congr_ae hConst, setLIntegral_const, hFibre] at hIntegral
  rw [Set.inter_comm] at hIntegral
  change uniformOn S {π} * μ {tx | finiteDeadlines tx = b} =
    μ {tx | Y tx = π ∧ finiteDeadlines tx = b} at hIntegral
  have hReal := congrArg ENNReal.toReal hIntegral.symm
  rw [ENNReal.toReal_mul, mul_comm] at hReal
  exact hReal

end LuceCycles.TwoPaths.InitialLaw
