/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistDefs

noncomputable section
open Classical
namespace Laminar

/-- Uniform control of an affine perturbation over a compact parameter set.
The baseline has a positive minimum and the perturbation has bounded magnitude. -/
lemma coexist_uniform_affine_positive {α : Type*} [TopologicalSpace α]
    {T : Set α} (hT : IsCompact T) (hne : T.Nonempty) (A B : α → ℝ)
    (hA : ContinuousOn A T) (hB : ContinuousOn B T) (hpos : ∀ t ∈ T, 0 < A t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ T, ∀ u ∈ Set.Icc (0 : ℝ) ε, 0 < A t + u * B t := by
  obtain ⟨a, ha, hmin⟩ := hT.exists_isMinOn hne hA
  obtain ⟨b, hb, hmax⟩ := hT.exists_isMaxOn hne hB.abs
  let m := A a
  let M := |B b|
  have hm : 0 < m := hpos a ha
  have hM : 0 ≤ M := abs_nonneg _
  let ε := (m / 2) / (M + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have heq : ε * (M + 1) = m / 2 := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε, hε, ?_⟩
  intro t ht u hu
  have hAt : m ≤ A t := hmin ht
  have hBt : |B t| ≤ M := hmax ht
  have hBlo : -M ≤ B t := (abs_le.mp hBt).1
  have hmul := mul_nonneg hu.1 (show 0 ≤ B t + M by linarith)
  have hmul' := mul_nonneg (show 0 ≤ ε - u by linarith [hu.2]) hM
  nlinarith

/-- A single positive perturbation size works for finitely many continuous
affine inequalities along the whole compact path. -/
lemma coexist_finite_uniform_positive {α ι : Type*} [TopologicalSpace α]
    {T : Set α} (hT : IsCompact T) (hne : T.Nonempty) (J : Finset ι) (A B : ι → α → ℝ)
    (hA : ∀ i ∈ J, ContinuousOn (A i) T) (hB : ∀ i ∈ J, ContinuousOn (B i) T)
    (hpos : ∀ i ∈ J, ∀ t ∈ T, 0 < A i t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ J, ∀ t ∈ T, ∀ u ∈ Set.Icc (0 : ℝ) ε, 0 < A i t + u * B i t := by
  induction J using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i J hi ih =>
    obtain ⟨ε, hε, he⟩ := coexist_uniform_affine_positive hT hne (A i) (B i)
      (hA i (by simp)) (hB i (by simp)) (hpos i (by simp))
    obtain ⟨δ, hδ, hd⟩ := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      (fun j hj => hB j (Finset.mem_insert_of_mem hj)) (fun j hj => hpos j (Finset.mem_insert_of_mem hj))
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    intro j hj t ht u hu
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact he t ht u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
    · exact hd j hj t ht u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩

end Laminar
