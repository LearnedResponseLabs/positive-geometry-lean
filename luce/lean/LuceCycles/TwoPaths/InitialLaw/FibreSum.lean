-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.InitialLaw.Observations
import LuceCycles.Tier2.FiniteLaw

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LuceCycles.TwoPaths.InitialLaw

private theorem chance_partition_by {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Fintype β] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → β} (hf : Measurable f) {E : Set α} (hE : MeasurableSet E) :
    chance μ E = ∑ b, chance μ (E ∩ f ⁻¹' {b}) := by
  have hUnion : (⋃ b, E ∩ f ⁻¹' {b}) = E := by
    ext x
    simp
  have hDis : Pairwise (fun a b : β => Disjoint (E ∩ f ⁻¹' {a}) (E ∩ f ⁻¹' {b})) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x ha hb
    exact hab ((show f x = a from ha.2).symm.trans (show f x = b from hb.2))
  change μ.real E = _
  calc
    μ.real E = μ.real (⋃ b, E ∩ f ⁻¹' {b}) := congrArg μ.real hUnion.symm
    _ = _ := measureReal_iUnion_fintype hDis (fun b => hE.inter (hf (measurableSet_singleton b)))

private theorem deadline_rank_mass {n : ℕ} {arr : Arrangement} {d : ℝ}
    (h : DeadlineFibres n arr d) (b : Fin n → Fin (n + 1))
    (A : Set (Equiv.Perm (Fin n))) :
    chance (deadlineLaw n arr d) {tx | rankMap tx.1 ∈ A ∧ finiteDeadlines tx = b} =
      chance (deadlineLaw n arr d) {tx | finiteDeadlines tx = b} *
        chance (uniformOn {σ | respectsDeadlines (fun i => (b i).val) σ}) A := by
  classical
  let μ := deadlineLaw n arr d
  let ν := uniformOn {σ | respectsDeadlines (fun i => (b i).val) σ}
  let Y := fun tx : DeadlineSample n => rankMap tx.1
  let F := {tx : DeadlineSample n | finiteDeadlines tx = b}
  let G := Y ⁻¹' A ∩ F
  have hG : MeasurableSet G :=
    (measurable_rank A.toFinite.measurableSet).inter
      (measurable_deadline_counts (measurableSet_singleton b))
  change chance μ G = chance μ F * chance ν A
  rw [chance_partition_by μ measurable_rank hG, Tier2.chance_sum ν A, Finset.mul_sum]
  have hFilter : A.toFinite.toFinset = Finset.univ.filter (· ∈ A) := by
    ext x
    simp
  rw [hFilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro π _
  by_cases hπ : π ∈ A
  · have heq : G ∩ Y ⁻¹' {π} = {tx | rankMap tx.1 = π ∧ finiteDeadlines tx = b} := by
      ext tx
      change (Y tx ∈ A ∧ tx ∈ F) ∧ Y tx = π ↔ Y tx = π ∧ tx ∈ F
      constructor
      · exact fun hx => ⟨hx.2, hx.1.2⟩
      · exact fun hx => ⟨⟨hx.1.symm ▸ hπ, hx.2⟩, hx.1⟩
    rw [heq]
    simpa only [Set.Finite.mem_toFinset, hπ, if_true] using h b π
  · have heq : G ∩ Y ⁻¹' {π} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro tx hx
      exact hπ ((show Y tx = π from hx.2) ▸ hx.1.1)
    rw [heq]
    simp [chance, hπ]

private theorem windowPart_lt_three {n : ℕ} (arr : Arrangement) (j : Fin n) :
    windowPart arr j < 3 := by
  cases arr <;> simp only [windowPart]
  · decide
  · split_ifs <;> decide

private def allotmentCode {n : ℕ} (arr : Arrangement) (σ : Equiv.Perm (Fin n)) : Fin n → Fin 3 :=
  fun i => ⟨windowPart arr (σ i), windowPart_lt_three arr (σ i)⟩

private theorem allotmentCode_eq {n : ℕ} (arr : Arrangement) (σ : Equiv.Perm (Fin n))
    (ρ : Fin n → Fin 3) :
    allotmentCode arr σ = ρ ↔ allottedPart (windowPart arr) σ = fun i => (ρ i).val := by
  constructor
  · exact fun h => congrArg (fun r i => (r i).val) h
  · intro h
    funext i
    exact Fin.ext (congrFun h i)

/-- Sum the joint mass over the deadlines and the allotments, as in Lemma 10.1(a)–(b). -/
theorem sum_over_allotments : ChanceEqSumFibres := by
  classical
  intro n arr d h E
  let μ := deadlineLaw n arr d
  let B := (finiteDeadlines : DeadlineSample n → Fin n → Fin (n + 1))
  let Y := fun tx : DeadlineSample n => rankMap tx.1
  let E₀ := {tx : DeadlineSample n | E (Y tx) (fun i => (B tx i).val)}
  have hE₀ : MeasurableSet E₀ :=
    (measurable_rank.prodMk measurable_deadline_counts)
      (Set.toFinite {p : Equiv.Perm (Fin n) × (Fin n → Fin (n + 1)) |
        E p.1 (fun i => (p.2 i).val)}).measurableSet
  change chance μ {tx | E (Y tx) (deadlinesFrom (deadlineObservation tx))} = _
  simp_rw [← deadline_counts_val]
  change chance μ E₀ = _
  rw [chance_partition_by μ measurable_deadline_counts hE₀]
  apply Finset.sum_congr rfl
  intro b _
  let S := {σ : Equiv.Perm (Fin n) | respectsDeadlines (fun i => (b i).val) σ}
  let U := {σ : Equiv.Perm (Fin n) | E σ (fun i => (b i).val)}
  let F := {tx : DeadlineSample n | B tx = b}
  let Z := allotmentCode arr ∘ Y
  have hZ : Measurable Z := Measurable.of_discrete.comp measurable_rank
  have hF : MeasurableSet F := measurable_deadline_counts (measurableSet_singleton b)
  change chance μ (E₀ ∩ F) = _
  rw [chance_partition_by μ hZ (hE₀.inter hF)]
  apply Finset.sum_congr rfl
  intro ρ _
  let T := {σ : Equiv.Perm (Fin n) | allottedPart (windowPart arr) σ = fun i => (ρ i).val}
  have hT : ∀ tx, Z tx = ρ ↔ Y tx ∈ T := fun tx => allotmentCode_eq arr (Y tx) ρ
  have hJoint : (E₀ ∩ F) ∩ Z ⁻¹' {ρ} =
      {tx | Y tx ∈ T ∩ U ∧ B tx = b} := by
    ext tx
    change (E (Y tx) (fun i => (B tx i).val) ∧ B tx = b) ∧ Z tx = ρ ↔
      (Y tx ∈ T ∧ E (Y tx) (fun i => (b i).val)) ∧ B tx = b
    rw [hT]
    by_cases hb : B tx = b <;> simp [hb, and_comm]
  have hBoard : deadlineCompletions (fun i => (b i).val) (windowPart arr) (fun i => (ρ i).val)
      (emptyGraph n) = S ∩ T := by
    ext σ
    change (∀ i j, (none : Option (Fin n)) = some j → σ i = j) ∧ (σ ∈ S ∧ σ ∈ T) ↔
      σ ∈ S ∧ σ ∈ T
    simp
  have hWeight : {tx : DeadlineSample n | B tx = b ∧ Y tx ∈ T} =
      {tx | Y tx ∈ T ∧ B tx = b} := by
    ext tx
    exact and_comm
  change chance μ ((E₀ ∩ F) ∩ Z ⁻¹' {ρ}) =
    chance μ {tx | B tx = b ∧ Y tx ∈ T} *
      chance (uniformOn (deadlineCompletions _ _ _ (emptyGraph n))) U
  rw [hJoint, hWeight, hBoard, deadline_rank_mass h b (T ∩ U), deadline_rank_mass h b T]
  change chance μ F * chance (uniformOn S) (T ∩ U) =
    chance μ F * chance (uniformOn S) T * chance (uniformOn (S ∩ T)) U
  have hSplit := congrArg ENNReal.toReal (uniformOn_inter (s := S) (t := T) (u := U) S.toFinite)
  rw [ENNReal.toReal_mul] at hSplit
  change chance (uniformOn S) (T ∩ U) =
    chance (uniformOn (S ∩ T)) U * chance (uniformOn S) T at hSplit
  rw [hSplit]
  ring

end LuceCycles.TwoPaths.InitialLaw
