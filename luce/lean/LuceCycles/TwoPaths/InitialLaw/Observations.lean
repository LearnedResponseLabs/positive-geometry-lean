-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets
import LuceCycles.Sanity

open MeasureTheory
open scoped BigOperators

namespace LuceCycles.TwoPaths.InitialLaw

private theorem measurable_count {α β : Type*} [MeasurableSpace α] [Fintype β]
    (P : α → β → Prop) [∀ x, DecidablePred (P x)] (hP : ∀ i, MeasurableSet {x | P x i}) :
    Measurable (fun x => (Finset.univ.filter (P x)).card) := by
  classical
  have hEq : (fun x => (Finset.univ.filter (P x)).card) =
      fun x => ∑ i : β, if P x i then (1 : ℕ) else 0 := by
    funext x
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hEq]
  exact Finset.measurable_sum _ (fun i _ =>
    Measurable.ite (hP i) measurable_const measurable_const)

private theorem measurable_orderedTime {n : ℕ} (j : Fin n) :
    Measurable (fun t : Clocks n => orderedTime t j) := by
  classical
  apply measurable_of_Iio
  intro x
  have hEq : {t : Clocks n | orderedTime t j < x} =
      {t | j.val < (Finset.univ.filter (fun i => t i < x)).card} := by
    ext t
    have h := Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := j) (a := x) (Tuple.monotone_sort t)
    have hCard : (Finset.univ.filter (fun i => (t ∘ Tuple.sort t) i < x)).card =
        (Finset.univ.filter (fun i => t i < x)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Equiv.sum_comp (Tuple.sort t) (fun i => if t i < x then (1 : ℕ) else 0)
    change t (Tuple.sort t j) < x ↔ j.val < (Finset.univ.filter (fun i => t i < x)).card
    rw [← hCard]
    exact h.symm
  change MeasurableSet {t : Clocks n | orderedTime t j < x}
  rw [hEq]
  exact measurableSet_lt measurable_const
    (measurable_count _ (fun i => measurableSet_lt (measurable_pi_apply i) measurable_const))

theorem measurable_observation {n : ℕ} :
    Measurable (deadlineObservation (n := n)) := by
  unfold deadlineObservation
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro i
    unfold secondTime
    fun_prop
  · apply measurable_pi_lambda
    intro j
    exact (measurable_orderedTime j).comp measurable_fst

private theorem deadline_count_le {n : ℕ} (obs : Clocks n × Clocks n) (i : Fin n) :
    deadlinesFrom obs i ≤ n := by
  classical
  unfold deadlinesFrom
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

noncomputable def observationCounts {n : ℕ} (obs : Clocks n × Clocks n) : Fin n → Fin (n + 1) :=
  fun i => ⟨deadlinesFrom obs i, Nat.lt_succ_of_le (deadline_count_le obs i)⟩

theorem measurable_observationCounts {n : ℕ} : Measurable (observationCounts (n := n)) := by
  classical
  apply measurable_pi_lambda
  intro i
  have hm : Measurable (fun obs : Clocks n × Clocks n => deadlinesFrom obs i) := by
    apply measurable_count
    intro j
    exact measurableSet_lt ((measurable_pi_apply j).comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst)
  have hEq : (fun obs : Clocks n × Clocks n => observationCounts obs i) =
      (fun b : ℕ => (⟨min n b, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ :
        Fin (n + 1))) ∘ (fun obs => deadlinesFrom obs i) := by
    funext obs
    apply Fin.ext
    exact (min_eq_right (deadline_count_le obs i)).symm
  rw [hEq]
  exact Measurable.of_discrete.comp hm

theorem finiteDeadlines_eq_observationCounts {n : ℕ} (tx : DeadlineSample n) :
    finiteDeadlines tx = observationCounts (deadlineObservation tx) := by
  funext i
  apply Fin.ext
  exact min_eq_right (deadline_count_le (deadlineObservation tx) i)

theorem measurable_deadline_counts {n : ℕ} : Measurable (finiteDeadlines (n := n)) := by
  have hEq : (finiteDeadlines (n := n)) = observationCounts ∘ deadlineObservation :=
    funext finiteDeadlines_eq_observationCounts
  rw [hEq]
  exact measurable_observationCounts.comp measurable_observation

theorem deadline_counts_val {n : ℕ} (tx : DeadlineSample n) :
    (fun i => (finiteDeadlines tx i).val) = deadlinesFrom (deadlineObservation tx) := by
  rw [finiteDeadlines_eq_observationCounts]
  rfl

theorem measurable_rank {n : ℕ} : Measurable (fun tx : DeadlineSample n => rankMap tx.1) :=
  (Sanity.rankMap_measurable n).comp measurable_fst

end LuceCycles.TwoPaths.InitialLaw
