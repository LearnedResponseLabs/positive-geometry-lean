-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier2.Targets
import LuceCycles.Tier2.SwapLaw
import LuceCycles.Tier2.Block

open Equiv Equiv.Perm Relation MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LuceCycles.Tier2

@[simp] theorem emptyGraph_freeLabel {n : ℕ} (i : Fin n) : FreeLabel (emptyGraph n) i := rfl

@[simp] theorem emptyGraph_freeSlot {n : ℕ} (j : Fin n) : FreeSlot (emptyGraph n) j := by
  simp [FreeSlot, emptyGraph]

@[simp] theorem emptyGraph_reaches {n : ℕ} {i j : Fin n} :
    Reaches (emptyGraph n) i j ↔ i = j := by
  refine ⟨fun h => freeLabel_reaches_eq (emptyGraph_freeLabel i) h, ?_⟩
  rintro rfl
  exact .refl

@[simp] theorem emptyGraph_open {n : ℕ} (i : Fin n) : ¬ ClosedComponent (emptyGraph n) i :=
  open_of_freeSlot (emptyGraph_freeSlot i)

@[simp] theorem emptyGraph_sameComponent {n : ℕ} {i j : Fin n} :
    SameComponent (emptyGraph n) i j ↔ i = j := by
  simp [SameComponent, eq_comm (a := j) (b := i)]

theorem emptyGraph_externalSlots {n : ℕ} {rows slots : Finset (Fin n)} (hd : Disjoint rows slots) :
    externalSlots (emptyGraph n) rows slots = slots := by
  ext j
  rw [mem_externalSlots]
  simp only [emptyGraph_freeSlot, emptyGraph_reaches, true_and]
  refine ⟨And.left, fun hj => ⟨hj, ?_⟩⟩
  rintro ⟨i, hi, rfl⟩
  exact Finset.disjoint_left.1 hd hi hj

theorem block_instance : lem_block_hypotheses := by
  let G := emptyGraph 6
  let rows : Finset (Fin 6) := {0, 1, 2}
  let slots : Finset (Fin 6) := {3, 4, 5}
  let S := blockSupport G rows slots
  let π : Perm (Fin 6) := swap 0 3 * swap 1 4 * swap 2 5
  have hS : S.Nonempty := by
    refine ⟨π, ?_, ?_⟩
    · simp [G]
    · have him : rows.image π = slots := by decide
      rw [← Finset.coe_image, him]
  let μ := uniformOn S
  refine ⟨6, 3, G, rows, slots, μ, 1, isProbabilityMeasure_uniformOn S.toFinite hS,
    by decide, ?_, fun i _ => emptyGraph_freeLabel i, fun j _ => emptyGraph_freeSlot j,
    uniform_supported S, uniform_block_switch, by decide, by norm_num, by norm_num, 0, 1, ?_⟩
  · change 3 ≤ (externalSlots (emptyGraph 6) rows slots).card
    rw [emptyGraph_externalSlots (show Disjoint rows slots by decide)]
    decide
  · simp [G]

theorem holdback_instance : lem_holdback_hypotheses := by
  classical
  let G := emptyGraph 13
  let held : Finset (Fin 13) := Finset.univ.erase 12
  let S := completions G
  let μ := uniformOn S
  have hS : S.Nonempty := ⟨1, by simp [S, G]⟩
  have hSw : SwitchBound μ G (freeRows G) (freeSlots G) 1 := by
    simpa only [blockSupport_all_free] using
      (uniform_block_switch (G := G) (rows := freeRows G) (slots := freeSlots G))
  refine ⟨13, 13, 12, G, held, μ, 1, isProbabilityMeasure_uniformOn S.toFinite hS,
    by decide, by decide, by decide, ?_, fun j _ => emptyGraph_freeSlot j, uniform_supported S,
    ?_, by decide, ?_, 0, 1, by simp [G]⟩
  · simp [G]
  · simpa only [coe_freeRows, coe_freeSlots] using hSw
  · have hlog : Real.log (13 : ℝ) ≤ 4 := calc
      Real.log 13 ≤ Real.log (2 ^ 4) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    unfold holdbackBound
    norm_num
    linarith

private def flipTwo : Perm (Fin 2) := swap 0 1

private theorem flipTwo_ne_one : flipTwo ≠ 1 := by
  intro h
  have hh := congrArg (fun π : Perm (Fin 2) => π 0) h
  norm_num [flipTwo] at hh

private theorem permFinTwo (π : Perm (Fin 2)) : π = 1 ∨ π = flipTwo := by
  have hcases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> decide
  have h0 := hcases (π 0)
  have h1 := hcases (π 1)
  have hne : π 0 ≠ π 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (π.injective h)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact (hne (h0.trans h1.symm)).elim
  · left
    apply Equiv.ext
    intro i
    fin_cases i <;> assumption
  · right
    apply Equiv.ext
    intro i
    fin_cases i <;> simp_all [flipTwo]
  · exact (hne (h0.trans h1.symm)).elim

private noncomputable def biasedTwo : Measure (Perm (Fin 2)) :=
  ENNReal.ofReal (2 / 3) • Measure.dirac 1 + ENNReal.ofReal (1 / 3) • Measure.dirac flipTwo

private theorem biasedTwo_probability : IsProbabilityMeasure biasedTwo := by
  constructor
  simp only [biasedTwo, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  norm_num

private theorem biasedTwo_one : chance biasedTwo {1} = 2 / 3 := by
  classical
  norm_num [biasedTwo, chance, measureReal_def, flipTwo_ne_one]

private theorem biasedTwo_flip : chance biasedTwo {flipTwo} = 1 / 3 := by
  classical
  norm_num [biasedTwo, chance, measureReal_def, Ne.symm flipTwo_ne_one]

private theorem biasedTwo_bounds (π : Perm (Fin 2)) :
    (1 / 3 : ℝ) ≤ chance biasedTwo {π} ∧ chance biasedTwo {π} ≤ 2 * (1 / 3) := by
  rcases permFinTwo π with rfl | rfl <;> norm_num [biasedTwo_one, biasedTwo_flip]

theorem final_instance : lem_final_hypotheses := by
  classical
  let G := emptyGraph 2
  letI := biasedTwo_probability
  have hS : SupportedBy biasedTwo (completions G) := by simp [G, SupportedBy]
  have hSb : SupportedBy biasedTwo (blockSupport G (freeRows G) (freeSlots G)) := by
    rwa [blockSupport_all_free]
  refine ⟨2, 2, G, biasedTwo, Real.log 2, 2, biasedTwo_probability, hS, ?_, ?_, ?_, ?_,
    by norm_num, ?_, 0, 1, by simp [G]⟩
  · simp [G]
  · simp [G]
  · intro π _ σ _
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hπ := biasedTwo_bounds π
    have hσ := biasedTwo_bounds σ
    exact ⟨by linarith, by linarith⟩
  · intro he
    have hu : chance (uniformCompletion G) {1} = 1 / 2 := by
      change chance (uniformCompletion (emptyGraph 2)) {1} = 1 / 2
      rw [uniformCompletion, completions_emptyGraph, chance_uniform]
      norm_num [Fintype.card_perm]
    have h := biasedTwo_one
    rw [he, hu] at h
    norm_num at h
  · have hSw := switch_of_atom_bounds (by norm_num : (0 : ℝ) ≤ 2) hSb
      (fun π _ => biasedTwo_bounds π)
    simpa only [coe_freeRows, coe_freeSlots] using hSw

theorem switch_instance : lem_switch_hypotheses := by
  let G := emptyGraph 4
  let b (i : Fin 4) : ℕ := if i = 3 then 2 else 4
  let part (_ : Fin 4) : ℕ := 0
  let obs := combineGraphs G ⟨fun u => if u = 2 then some 0 else none⟩
  let π : Perm (Fin 4) := swap 0 2 * swap 1 3
  let σ : Perm (Fin 4) := swap 0 2
  have hcomp (τ : Perm (Fin 4)) (hτ : τ 2 = 0) : τ ∈ completions obs := by
    intro i j h
    by_cases hi : i = 2
    · subst i
      have hj : (0 : Fin 4) = j := by simpa [obs, combineGraphs, G, emptyGraph] using h
      exact hτ.trans hj
    · simp [obs, combineGraphs, G, emptyGraph, hi] at h
  refine ⟨4, b, part, part, G, 2, 0, 0, 1,
    ⟨π, hcomp π (by decide), ?_, rfl⟩, emptyGraph_freeLabel 2, emptyGraph_freeSlot 0,
    rfl, rfl, by simp [G], rfl, ?_, σ, hcomp σ (by decide), rfl, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro j _ _
    fin_cases j <;> decide
  · intro h
    exact (by decide : ¬ index (σ 3) ≤ b 3) (h 3)

end LuceCycles.Tier2
