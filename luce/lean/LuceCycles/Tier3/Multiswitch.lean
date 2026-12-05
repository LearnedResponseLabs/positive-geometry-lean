-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Statements.Section10
import LuceCycles.Tier2.FiniteLaw
import LuceCycles.Tier3.HeadReturns
import LuceCycles.Tier3.CyclePartitions

open Equiv Equiv.Perm MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LuceCycles.Tier3

theorem permuteHeads_completion {n r : ℕ} {heads : Fin r → Fin n}
    (hinj : Function.Injective heads) (τ : Perm (Fin r)) {G : PartialGraph n}
    {b part rows : Fin n → ℕ} {p : ℕ}
    (hfree : ∀ i, FreeLabel G (heads i) ∧ rows (heads i) = p)
    (hdeadline : ∀ j, part j = p → FreeSlot G j → ∀ i, index j ≤ b (heads i))
    {σ : Perm (Fin n)} (hσ : σ ∈ deadlineCompletions b part rows G) :
    σ * permuteHeads hinj τ ∈ deadlineCompletions b part rows G := by
  obtain ⟨hc, hb, hp⟩ := hσ
  have hallot (i : Fin n) : part (σ i) = rows i := congrFun hp i
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hi : i ∉ range heads := by
      rintro ⟨a, rfl⟩
      rw [(hfree a).1] at hij
      cases hij
    rw [mul_apply, permuteHeads_off hinj τ hi]
    exact hc i j hij
  · intro i
    rw [mul_apply]
    by_cases hi : i ∈ range heads
    · obtain ⟨a, rfl⟩ := hi
      rw [permuteHeads_apply]
      exact hdeadline _ ((hallot _).trans (hfree (τ a)).2)
        (Tier2.image_freeSlot hc (hfree (τ a)).1) a
    · rw [permuteHeads_off hinj τ hi]
      exact hb i
  · funext i
    change part (σ (permuteHeads hinj τ i)) = rows i
    by_cases hi : i ∈ range heads
    · obtain ⟨a, rfl⟩ := hi
      rw [permuteHeads_apply, hallot, (hfree (τ a)).2, (hfree a).2]
    · rw [permuteHeads_off hinj τ hi, hallot]

private theorem head_fibers_eq {n r : ℕ} {heads : Fin r → Fin n}
    (hinj : Function.Injective heads) {S : Set (Perm (Fin n))}
    (hstable : ∀ τ : Perm (Fin r), ∀ σ ∈ S, σ * permuteHeads hinj τ ∈ S)
    (π ρ : Perm (Fin r)) :
    chance (uniformOn S) {σ | headPermutation σ hinj = π} =
      chance (uniformOn S) {σ | headPermutation σ hinj = ρ} := by
  let τ := π⁻¹ * ρ
  let f (σ : Perm (Fin n)) := σ * permuteHeads hinj τ
  have hmap : ∀ σ, headPermutation (f σ) hinj = headPermutation σ hinj * τ :=
    fun σ => headPermutation_mul σ hinj τ
  apply Tier2.chance_uniform_bijOn (f := f)
  refine ⟨?_, fun x _ y _ h => mul_right_cancel h, ?_⟩
  · rintro σ ⟨hs, hπ⟩
    change headPermutation σ hinj = π at hπ
    refine ⟨hstable _ _ hs, ?_⟩
    change headPermutation (f σ) hinj = ρ
    rw [hmap, hπ]
    simp [τ]
  · rintro σ ⟨hs, hρ⟩
    let σ₀ := σ * permuteHeads hinj τ⁻¹
    have hf : f σ₀ = σ := by simp [f, σ₀, permuteHeads_inv, mul_assoc]
    refine ⟨σ₀, ⟨hstable _ σ hs, ?_⟩, hf⟩
    change headPermutation σ₀ hinj = π
    change headPermutation σ hinj = ρ at hρ
    rw [headPermutation_mul, hρ]
    simp [τ, mul_inv_rev]

theorem head_uniform {n r : ℕ} {heads : Fin r → Fin n}
    (hinj : Function.Injective heads) {S : Set (Perm (Fin n))} (hS : S.Nonempty)
    (hstable : ∀ τ : Perm (Fin r), ∀ σ ∈ S, σ * permuteHeads hinj τ ∈ S) :
    (uniformOn S).map (fun σ => headPermutation σ hinj) = uniformFinite (Perm (Fin r)) := by
  classical
  let ν := (uniformOn S).map (fun σ => headPermutation σ hinj)
  letI := isProbabilityMeasure_uniformOn S.toFinite hS
  letI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  letI : IsProbabilityMeasure (uniformFinite (Perm (Fin r))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ ⟨1, Set.mem_univ _⟩
  have heq (π ρ : Perm (Fin r)) : ν.real {π} = ν.real {ρ} := by
    simpa only [ν, map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _),
      Set.preimage, Set.mem_singleton_iff, chance] using head_fibers_eq hinj hstable π ρ
  change ν = _
  apply Measure.ext_of_measureReal_singleton
  intro π
  have hsum : (∑ ρ : Perm (Fin r), ν.real {ρ}) = 1 := by
    simp
  simp_rw [fun ρ => heq ρ π] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  unfold uniformFinite
  change ν.real {π} = chance (uniformOn univ) {π}
  rw [Tier2.chance_uniform]
  simp only [Set.univ_inter, Set.ncard_singleton, Nat.cast_one, Set.ncard_univ,
    Nat.card_eq_fintype_card]
  exact (eq_div_iff (by positivity)).2 (by simpa [mul_comm] using hsum)

theorem multiswitch_of_heads {n r : ℕ} {heads : Fin r → Fin n}
    (hinj : Function.Injective heads) {S : Set (Perm (Fin n))} (hS : S.Nonempty)
    (hstable : ∀ τ : Perm (Fin r), ∀ σ ∈ S, σ * permuteHeads hinj τ ∈ S) :
    (∀ σ ∈ S, Function.Bijective (nextMarkedPath σ heads)) ∧
    (uniformOn S).map (fun σ => nextMarkedPath σ heads) =
      (uniformFinite (Perm (Fin r))).map (fun (π : Perm (Fin r)) i => π i) ∧
    ∀ (k : ℕ) (block : Fin r → Fin k), Function.Surjective block →
      chance (uniformOn S) {σ | ∀ i j, σ.SameCycle (heads i) (heads j) ↔ block i = block j} =
        (∏ l : Fin k, ((Set.ncard {i | block i = l} - 1).factorial : ℝ)) / r.factorial := by
  have h := head_uniform hinj hS hstable
  refine ⟨fun σ _ => next_head_bijective σ hinj, ?_, ?_⟩
  · rw [← h, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  · intro k block _
    let E : Set (Perm (Fin r)) := {π | ∀ i j, π.SameCycle i j ↔ block i = block j}
    have hE : {σ : Perm (Fin n) | ∀ i j, σ.SameCycle (heads i) (heads j) ↔ block i = block j} =
        (fun σ => headPermutation σ hinj) ⁻¹' E := by
      ext σ
      simp only [Set.mem_setOf_eq, Set.mem_preimage, E, sameCycle_headPermutation]
    rw [hE]
    change _ = _
    calc
      _ = chance ((uniformOn S).map (fun σ => headPermutation σ hinj)) E := by
        exact (map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete).symm
      _ = _ := by
        rw [h, uniformFinite, Tier2.chance_uniform, Set.univ_inter, Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin, cycle_partition_card block,
          Nat.cast_prod]

theorem multiswitch : Statements.lem_multiswitch := by
  intro n r b part rows G fixed heads p
  dsimp only
  intro hS _ hfree hdistinct hdeadline
  have hinj : Function.Injective heads := by
    intro i j he
    by_contra hne
    exact hdistinct i j hne (Or.inl (he ▸ Relation.ReflTransGen.refl))
  exact multiswitch_of_heads hinj hS (fun τ _ hσ =>
    permuteHeads_completion hinj τ hfree hdeadline hσ)

end LuceCycles.Tier3
