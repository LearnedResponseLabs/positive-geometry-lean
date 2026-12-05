-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Matching
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace LuceCycles.Tier2

section FiniteLaw

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
variable {μ : Measure α}

theorem chance_sum (μ : Measure α) [IsFiniteMeasure μ] (S : Set α) :
    chance μ S = ∑ x ∈ S.toFinite.toFinset, chance μ {x} := by
  classical
  change μ.real S = ∑ x ∈ S.toFinite.toFinset, μ.real {x}
  rw [sum_measureReal_singleton, Set.Finite.coe_toFinset]

omit [Fintype α] [MeasurableSingletonClass α] in
theorem chance_inter_support (hS : SupportedBy μ S) (E : Set α) :
    chance μ (E ∩ S) = chance μ E := by
  apply measureReal_congr
  filter_upwards [hS] with x hx
  exact propext (and_iff_left hx)

omit [Fintype α] [MeasurableSingletonClass α] in
theorem chance_le_on_support [IsFiniteMeasure μ] {S E F : Set α}
    (hS : SupportedBy μ S) (hEF : E ∩ S ⊆ F) : chance μ E ≤ chance μ F := by
  rw [← chance_inter_support hS E]
  exact measureReal_mono hEF

omit [Fintype α] [MeasurableSingletonClass α] in
theorem chance_eq_on_support {S E F : Set α} (hS : SupportedBy μ S)
    (hEF : ∀ x ∈ S, x ∈ E ↔ x ∈ F) : chance μ E = chance μ F := by
  unfold chance
  apply measureReal_congr
  filter_upwards [hS] with x hx
  exact propext (hEF x hx)

omit [Fintype α] [MeasurableSingletonClass α] in
theorem support_nonempty [IsProbabilityMeasure μ] {S : Set α} (hS : SupportedBy μ S) :
    S.Nonempty := by
  apply nonempty_of_measureReal_ne_zero (μ := μ)
  have h := chance_inter_support hS (Set.univ : Set α)
  rw [Set.univ_inter] at h
  change chance μ S ≠ 0
  rw [h]
  simp [chance]

theorem chance_uniform (S E : Set α) :
    chance (uniformOn S) E = ((S ∩ E).ncard : ℝ) / S.ncard := by
  rw [chance, measureReal_def, uniformOn, cond_apply S.toFinite.measurableSet,
    Measure.count_apply_finite _ S.toFinite, Measure.count_apply_finite _ (S ∩ E).toFinite,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [Set.ncard_eq_toFinset_card S S.toFinite, Set.ncard_eq_toFinset_card (S ∩ E) (S ∩ E).toFinite]
  simp [div_eq_mul_inv, mul_comm]

theorem uniform_supported (S : Set α) :
    SupportedBy (uniformOn S) S := by
  rw [SupportedBy, ae_iff]
  change uniformOn S Sᶜ = 0
  rw [uniformOn_eq_zero_iff S.toFinite, inter_compl_self]

theorem chance_uniform_bijOn {S E F : Set α} {f : α → α}
    (h : BijOn f (S ∩ E) (S ∩ F)) : chance (uniformOn S) E = chance (uniformOn S) F := by
  rw [chance_uniform, chance_uniform, h.ncard_eq]

theorem chance_uniform_half {S E : Set α} (hS : S.Nonempty) (f : α → α)
    (hinv : Function.Involutive f) (hmem : MapsTo f S S)
    (hflip : ∀ x ∈ S, f x ∈ E ↔ x ∉ E) : chance (uniformOn S) E = 1 / 2 := by
  have hbij : BijOn f (S ∩ E) (S ∩ Eᶜ) := by
    refine ⟨?_, hinv.injective.injOn, ?_⟩
    · intro x hx
      exact ⟨hmem hx.1, fun hf => (hflip x hx.1).1 hf hx.2⟩
    · intro x hx
      exact ⟨f x, ⟨hmem hx.1, (hflip x hx.1).2 hx.2⟩, hinv x⟩
  have heq := chance_uniform_bijOn hbij
  have hsum := congrArg ENNReal.toReal (uniformOn_compl E S.toFinite hS)
  letI := isProbabilityMeasure_uniformOn S.toFinite hS
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hsum
  change chance (uniformOn S) E + chance (uniformOn S) Eᶜ = 1 at hsum
  linarith

end FiniteLaw

theorem image_freeSlot {n : ℕ} {G : PartialGraph n} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ completions G) {i : Fin n} (hi : FreeLabel G i) :
    FreeSlot G (π i) := by
  intro x hx
  have := π.injective (hπ x (π i) hx)
  subst x
  rw [hi] at hx
  cases hx

end LuceCycles.Tier2
