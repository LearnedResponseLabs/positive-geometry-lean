-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier1.CycleFacts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

open Filter MeasureTheory
open scoped BigOperators BoundedContinuousFunction Topology

namespace LuceCycles.Tier1

/-- A bounded continuous test for the square of the first ranked part. -/
noncomputable def firstSquare : (ℕ → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min 1 (x 0 ^ 2), continuous_const.min ((continuous_apply 0).pow 2)⟩ 1
    (by
      intro x y
      change |min 1 (x 0 ^ 2) - min 1 (y 0 ^ 2)| ≤ 1
      have hx : 0 ≤ min 1 (x 0 ^ 2) := le_min zero_le_one (sq_nonneg _)
      have hy : 0 ≤ min 1 (y 0 ^ 2) := le_min zero_le_one (sq_nonneg _)
      exact abs_le.mpr ⟨by linarith [min_le_left (1 : ℝ) (y 0 ^ 2)],
        by linarith [min_le_left (1 : ℝ) (x 0 ^ 2)]⟩)

private theorem gemWeight_mem (u : ℕ → Set.Icc (0 : ℝ) 1) (j : ℕ) :
    gemWeight u j ∈ Set.Icc (0 : ℝ) 1 := by
  have hleft : 0 ≤ stickRemaining u j :=
    Finset.prod_nonneg fun i _ => sub_nonneg.mpr (u i).2.2
  have hright : stickRemaining u j ≤ 1 :=
    Finset.prod_le_one (fun i _ => sub_nonneg.mpr (u i).2.2)
      (fun i _ => sub_le_self _ (u i).2.1)
  exact ⟨mul_nonneg hleft (u j).2.1,
    (mul_le_mul_of_nonneg_right hright (u j).2.1).trans (by simpa using (u j).2.2)⟩

private theorem measurable_rankedGEM :
    Measurable (fun u => decreasingRearrangement (gemWeight u)) := by
  apply measurable_pi_lambda
  intro j
  letI : Countable (Fin (j + 1) ↪ ℕ) :=
    (Function.Embedding.coe_injective (α := Fin (j + 1)) (β := ℕ)).countable
  apply Measurable.iSup
  intro e
  apply Measurable.iInf
  intro i
  unfold gemWeight stickRemaining
  fun_prop

private theorem firstGEM_le_firstRank (u : ℕ → Set.Icc (0 : ℝ) 1) :
    (u 0 : ℝ) ≤ decreasingRearrangement (gemWeight u) 0 := by
  unfold decreasingRearrangement
  have hInf (e : Fin 1 ↪ ℕ) : (⨅ i : Fin 1, gemWeight u (e i)) = gemWeight u (e 0) := by
    have heq : (fun i : Fin 1 => gemWeight u (e i)) = fun _ => gemWeight u (e 0) := by
      funext i
      rw [Subsingleton.elim i 0]
    rw [heq, ciInf_const]
  have hbound : BddAbove (Set.range (fun e : Fin 1 ↪ ℕ => ⨅ i : Fin 1, gemWeight u (e i))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨e, rfl⟩
    change (⨅ i : Fin 1, gemWeight u (e i)) ≤ 1
    rw [hInf]
    exact (gemWeight_mem u _).2
  have h := le_ciSup hbound (Fin.valEmbedding : Fin 1 ↪ ℕ)
  simpa [hInf, gemWeight, stickRemaining] using h

private theorem uniformStick_square :
    (∫ u : Set.Icc (0 : ℝ) 1, (u : ℝ) ^ 2 ∂uniformStick) = 1 / 3 := by
  let f : ℝ → ℝ := fun x => x ^ 2
  have h := (MeasurableEmbedding.subtype_coe
    (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))).integral_map
    (μ := uniformStick) f
  rw [uniformStick, uniform01, map_comap_subtype_coe measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_self] at h
  change (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2) =
    (∫ u : Set.Icc (0 : ℝ) 1, (u : ℝ) ^ 2 ∂uniformStick) at h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow] at h
  norm_num at h ⊢
  exact h.symm

theorem pd_firstSquare_mean :
    1 / 3 ≤ ∫ x, firstSquare x ∂poissonDirichlet := by
  letI : IsProbabilityMeasure stickInputs := by
    unfold stickInputs
    infer_instance
  have hmeas : Measurable (fun u : Set.Icc (0 : ℝ) 1 => (u : ℝ) ^ 2) :=
    measurable_subtype_coe.pow_const 2
  have hsmall : (∫ u : ℕ → Set.Icc (0 : ℝ) 1, (u 0 : ℝ) ^ 2 ∂stickInputs) = 1 / 3 := by
    rw [← uniformStick_square]
    have heval : Measurable (fun u : ℕ → Set.Icc (0 : ℝ) 1 => u 0) :=
      measurable_pi_apply 0
    rw [← integral_map (μ := stickInputs) (f := fun u : Set.Icc (0 : ℝ) 1 => (u : ℝ) ^ 2)
      heval.aemeasurable hmeas.aestronglyMeasurable]
    rw [stickInputs, Measure.infinitePi_map_eval]
  rw [← hsmall, poissonDirichlet, integral_map measurable_rankedGEM.aemeasurable
    firstSquare.continuous.measurable.aestronglyMeasurable]
  have hfirst : ∀ u : ℕ → Set.Icc (0 : ℝ) 1, (u 0 : ℝ) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    exact ⟨sq_nonneg _, (pow_le_pow_left₀ (u 0).2.1 (u 0).2.2 2).trans_eq (one_pow _)⟩
  apply integral_mono
  · exact (memLp_of_bounded (ae_of_all _ hfirst)
      (hmeas.comp (measurable_pi_apply 0)).aestronglyMeasurable 1).integrable (by norm_num)
  · have h := firstSquare.integrable
      (μ := stickInputs.map (fun u => decreasingRearrangement (gemWeight u)))
    exact (integrable_map_measure h.aestronglyMeasurable measurable_rankedGEM.aemeasurable).mp h
  · intro u
    change (u 0 : ℝ) ^ 2 ≤ min 1 ((decreasingRearrangement (gemWeight u) 0) ^ 2)
    exact le_min (hfirst u).2 (pow_le_pow_left₀ (u 0).2.1 (firstGEM_le_firstRank u) 2)

theorem normalized_largest_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (largestCycle σ : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
  have hcard := largest_le_card σ
  rw [Fintype.card_fin] at hcard
  refine ⟨by positivity, ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  · exact (div_le_one (by positivity)).2 (by exact_mod_cast hcard)

theorem ranked_firstSquare_integral (arr : Arrangement) (d : ℕ → ℝ) (k : ℕ) :
    (∫ x, firstSquare x ∂rankedCycleLaws arr d k) =
      ∫ σ, ((largestCycle σ : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ 2 ∂pathLaws arr d k := by
  rw [rankedCycleLaws, integral_map (Measurable.of_discrete : Measurable (normalizedCycles (n := k + 1))).aemeasurable
    firstSquare.continuous.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro σ
  change min 1 (((largestCycle σ : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ 2) = _
  have h := normalized_largest_mem σ
  exact min_eq_right ((pow_le_pow_left₀ h.1 h.2 2).trans_eq (one_pow _))

end LuceCycles.Tier1
