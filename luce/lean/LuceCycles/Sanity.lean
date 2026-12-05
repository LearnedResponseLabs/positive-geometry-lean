-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Limits
import LuceCycles.Defs.WindowPaths
import LuceCycles.Defs.Freezing
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace LuceCycles.Sanity

private theorem plMass_split {n : ℕ} (θ : Fin (n + 1) → ℝ) (p : Fin (n + 1))
    (π : Equiv.Perm (Fin n)) :
    plMass θ (Equiv.Perm.decomposeFin.symm (p, π)) =
      θ p / (∑ i, θ i) * plMass (fun i => θ (Equiv.swap 0 p i.succ)) π := by
  unfold plMass
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Equiv.Perm.decomposeFin_symm_apply_zero]
    simp only [Fin.zero_le, Finset.filter_true]
    rw [(Equiv.Perm.decomposeFin.symm (p, π)).bijective.sum_comp θ]
  · apply Finset.prod_congr rfl
    intro k _
    simp only [Equiv.Perm.decomposeFin_symm_apply_succ]
    congr 1
    rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
    simp [Equiv.Perm.decomposeFin_symm_apply_succ]

/-- Normalization of the Plackett–Luce masses, including sizes at most three. -/
theorem plMass_total {n : ℕ} (θ : Fin n → ℝ) (positive : ∀ i, 0 < θ i) :
    ∑ π : Equiv.Perm (Fin n), plMass θ π = 1 := by
  induction n with
  | zero =>
    haveI : Unique (Equiv.Perm (Fin 0)) := uniqueOfSubsingleton 1
    simp [plMass]
  | succ n ih =>
    rw [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type]
    simp only [Equiv.coe_toEmbedding, plMass_split]
    simp_rw [← Finset.mul_sum, ih _ (fun _ => positive _), mul_one]
    rw [← Finset.sum_div, div_self]
    exact (Finset.sum_pos (fun i _ => positive i) Finset.univ_nonempty).ne'

private theorem rate_zero {n : ℕ} (a : Arrangement) (i : Fin n) : rate a 0 i = 1 := by
  cases a <;> simp [rate, eta]

private theorem plMass_ones_constant {n : ℕ} (π : Equiv.Perm (Fin n)) :
    plMass (fun _ => 1) π = plMass (fun _ => 1) (1 : Equiv.Perm (Fin n)) := by
  rfl

private theorem plMass_ones {n : ℕ} (π : Equiv.Perm (Fin n)) :
    plMass (fun _ => 1) π = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ := by
  have h := plMass_total (n := n) (fun _ => 1) (fun _ => zero_lt_one)
  simp_rw [plMass_ones_constant, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hcard : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by positivity
  rw [plMass_ones_constant, ← one_div]
  apply (eq_div_iff hcard.ne').2
  simpa [mul_comm, one_div] using h

/-- At zero inverse temperature, the rank permutation is uniform. -/
theorem permLaw_zero (n : ℕ) (a : Arrangement) :
    permLaw n a 0 = uniformFinite (Equiv.Perm (Fin n)) := by
  classical
  have hRate : rate (n := n) a 0 = fun _ => 1 := funext (rate_zero a)
  apply Measure.ext_of_singleton
  intro π
  unfold permLaw uniformFinite
  have hcard : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by positivity
  simp [hRate, plMass_ones, uniformOn_univ, Finset.sum_apply, Measure.dirac_apply',
    Set.indicator, eq_comm, ENNReal.ofReal_inv_of_pos hcard]

private def transposition : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private def threeCycle : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private def cycleOfLength (σ : Equiv.Perm (Fin 3)) (s : Fin 3) : ℕ :=
  if σ s = s then 1 else (σ.cycleOf s).support.card

/-- Every marked size agrees with `cycleOf` on two explicit permutations. -/
theorem cycleOf_examples :
    (∀ i : Fin 3, cycleLength transposition i = cycleOfLength transposition i) ∧
    (∀ i : Fin 3, cycleLength threeCycle i = cycleOfLength threeCycle i) := by
  decide

/-- The explicit marked lengths in the same two permutations. -/
theorem marked_examples :
    (cycleLength transposition 0, cycleLength transposition 1, cycleLength transposition 2) =
      (2, 2, 1) ∧
    (cycleLength threeCycle 0, cycleLength threeCycle 1, cycleLength threeCycle 2) =
      (3, 3, 3) := by
  decide

/-- The identity has one length-one cycle for each label, then zero padding. -/
theorem identity_ranked (n j : ℕ) :
    rankedLength (1 : Equiv.Perm (Fin n)) j = if j < n then 1 else 0 := by
  have hs : (Multiset.replicate n 1).sort (fun a b : ℕ => a ≥ b) = List.replicate n 1 := by
    rw [← Multiset.coe_replicate, Multiset.coe_sort]
    exact List.mergeSort_eq_self (fun a b : ℕ => a ≥ b) (List.pairwise_replicate.mpr (Or.inr le_rfl))
  simp [rankedLength, cycleLengths, hs, List.getElem?_replicate]
  split <;> simp_all

private theorem stickRemaining_nonneg (u : ℕ → Set.Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ stickRemaining u k :=
  Finset.prod_nonneg fun j _ => sub_nonneg.mpr (u j).property.2

private theorem gem_sum_range (u : ℕ → Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (∑ j ∈ Finset.range k, gemWeight u j) = 1 - stickRemaining u k := by
  induction k with
  | zero => simp [stickRemaining]
  | succ k hk =>
    rw [Finset.sum_range_succ, hk]
    unfold gemWeight
    have hs : stickRemaining u (k + 1) = stickRemaining u k * (1 - (u k : ℝ)) :=
      Finset.prod_range_succ _ _
    rw [hs]
    ring

/-- GEM(1) weights are nonnegative and their total is at most one. -/
theorem gem_nonnegative_total (u : ℕ → Set.Icc (0 : ℝ) 1) :
    (∀ j, 0 ≤ gemWeight u j) ∧ Summable (gemWeight u) ∧ (∑' j, gemWeight u j) ≤ 1 := by
  have h₁ j : 0 ≤ gemWeight u j := mul_nonneg (stickRemaining_nonneg u j) (u j).property.1
  have h₂ k : (∑ j ∈ Finset.range k, gemWeight u j) ≤ 1 := by
    rw [gem_sum_range]
    exact sub_le_self _ (stickRemaining_nonneg u k)
  exact ⟨h₁, summable_of_sum_range_le h₁ h₂, Real.tsum_le_of_sum_range_le h₁ h₂⟩

private theorem measurable_gemWeight (j : ℕ) :
    Measurable (fun u : ℕ → Set.Icc (0 : ℝ) 1 => gemWeight u j) := by
  have coordinate (i : ℕ) : Measurable (fun u : ℕ → Set.Icc (0 : ℝ) 1 => (u i : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  unfold gemWeight stickRemaining
  exact (Finset.measurable_prod _ (fun i _ =>
    measurable_const.sub (coordinate i))).mul (coordinate j)

/-- The ranked GEM random variable is measurable in the product topology. -/
theorem rankedGEM_measurable :
    Measurable (fun u : ℕ → Set.Icc (0 : ℝ) 1 => decreasingRearrangement (gemWeight u)) := by
  refine measurable_pi_iff.2 fun k => ?_
  letI : Countable (Fin (k + 1) ↪ ℕ) :=
    Function.Embedding.countable
      ⟨fun e => (e : Fin (k + 1) → ℕ), Function.Embedding.coe_injective⟩
  exact Measurable.iSup (fun e => Measurable.iInf (fun i => measurable_gemWeight (e i)))

/-- The PD(1) pushforward is a probability law. -/
theorem poissonDirichlet_probability : IsProbabilityMeasure poissonDirichlet := by
  haveI : IsProbabilityMeasure stickInputs := by
    unfold stickInputs
    infer_instance
  unfold poissonDirichlet
  exact Measure.isProbabilityMeasure_map rankedGEM_measurable.aemeasurable

/-- The label ordering of the continuous clock model is a measurable random variable. -/
theorem finishingOrder_measurable (n : ℕ) : Measurable (finishingOrder (n := n)) := by
  refine measurable_to_countable' (f := finishingOrder (n := n)) fun (π : Equiv.Perm (Fin n)) => ?_
  have h : finishingOrder (n := n) ⁻¹' {π} =
      (⋂ i : Fin n, ⋂ j : Fin n, {t : Clocks n | i ≤ j → t (π i) ≤ t (π j)}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, {t : Clocks n | i < j → t (π i) = t (π j) → π i < π j}) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq, finishingOrder]
    rw [eq_comm, Tuple.eq_sort_iff]
    rfl
  rw [h]
  apply MeasurableSet.inter <;> refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  · by_cases hij : i ≤ j
    · simpa only [hij, true_implies] using
        measurableSet_le (measurable_pi_apply (π i)) (measurable_pi_apply (π j))
    · simp [hij]
  · by_cases hij : i < j
    · by_cases hπ : π i < π j
      · simp [hπ]
      · simp only [hij, hπ, true_implies, imp_false]
        change MeasurableSet ({t : Clocks n | t (π i) = t (π j)}ᶜ)
        exact (measurableSet_eq_fun (measurable_pi_apply (π i)) (measurable_pi_apply (π j))).compl
    · simp [hij]

/-- The inverse label-to-rank map of the continuous clock model is also measurable. -/
theorem rankMap_measurable (n : ℕ) : Measurable (rankMap (n := n)) :=
  (measurable_of_countable Equiv.symm).comp (finishingOrder_measurable n)

/-- Each full cycle multiset accounts for every label including fixed points. -/
theorem cycleLengths_total {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (cycleLengths σ).sum = n := by
  have h := Finset.card_le_univ σ.support
  simp only [Fintype.card_fin] at h
  simp [cycleLengths, Equiv.Perm.sum_cycleType, Nat.add_sub_of_le h]

private theorem inversion_sum_of_list {n : ℕ} (q : ℝ) (L : List (Equiv.Perm (Fin n)))
    (h : L.toFinset = Finset.univ) (distinct : L.Nodup) :
    (∑ π : Equiv.Perm (Fin n), q ^ inversions π) =
      ((L.map inversions).map fun k => q ^ k).sum := by
  rw [← h, List.sum_toFinset _ distinct]
  simp only [List.map_map, Function.comp_def]

private theorem inversion_power_sum (q : ℝ) {n : ℕ} (hn : n ≤ 3) :
    (∑ π : Equiv.Perm (Fin n), q ^ inversions π) = qFactorial n q := by
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn' with rfl | rfl | rfl | rfl
  · let L : List (Equiv.Perm (Fin 0)) := [1]
    have h : L.toFinset = Finset.univ := by decide
    have hn : L.Nodup := by decide
    have hi : L.map inversions = [0] := by decide
    rw [inversion_sum_of_list q L h hn, hi]
    simp [qFactorial]
  · let L : List (Equiv.Perm (Fin 1)) := [1]
    have h : L.toFinset = Finset.univ := by decide
    have hn : L.Nodup := by decide
    have hi : L.map inversions = [0] := by decide
    rw [inversion_sum_of_list q L h hn, hi]
    simp [qFactorial, Finset.sum_range_succ]
  · let L : List (Equiv.Perm (Fin 2)) := [1, Equiv.swap 0 1]
    have h : L.toFinset = Finset.univ := by decide
    have hn : L.Nodup := by decide
    have hi : L.map inversions = [0, 1] := by decide
    rw [inversion_sum_of_list q L h hn, hi]
    simp [qFactorial, Finset.prod_range_succ, Finset.sum_range_succ]
  · let L : List (Equiv.Perm (Fin 3)) :=
      [1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2,
        threeCycle, threeCycle.symm]
    have h : L.toFinset = Finset.univ := by decide
    have hn : L.Nodup := by decide
    have hi : L.map inversions = [0, 1, 1, 3, 2, 2] := by decide
    rw [inversion_sum_of_list q L h hn, hi]
    simp [qFactorial, Finset.prod_range_succ, Finset.sum_range_succ]
    ring

/-- The positive-q Mallows masses sum to one, including for n ≤ 3. -/
theorem mallows_probability (n : ℕ) (q : ℝ) (hq : 0 < q) :
    mallowsLaw n q Set.univ = 1 := by
  classical
  let Z := ∑ π : Equiv.Perm (Fin n), q ^ inversions π
  have hZ : 0 < Z := Finset.sum_pos (fun π _ => pow_pos hq _) Finset.univ_nonempty
  simp only [mallowsLaw, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  change (∑ π : Equiv.Perm (Fin n), ENNReal.ofReal (q ^ inversions π / Z)) = 1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun π _ => div_nonneg (pow_nonneg hq.le _) hZ.le),
    ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one]

private theorem identity_inversions (n : ℕ) : inversions (1 : Equiv.Perm (Fin n)) = 0 := by
  have h : Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < p.1) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun p _ hp => (not_lt_of_gt hp.1) hp.2
  change (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < p.1)).card = 0
  simp only [h, Finset.card_empty]

/-- At size at most three the identity Mallows mass is one over the q-factorial. -/
theorem mallows_identity_small (n : ℕ) (hn : n ≤ 3) (q : ℝ) (hq : 0 < q) :
    chance (mallowsLaw n q) {1} = 1 / qFactorial n q := by
  classical
  have hZ : 0 < qFactorial n q := by
    rw [← inversion_power_sum q hn]
    exact Finset.sum_pos (fun π _ => pow_pos hq _) Finset.univ_nonempty
  simp [chance, Measure.real, mallowsLaw, inversion_power_sum q hn, Measure.finsetSum_apply,
    Measure.smul_apply, Measure.dirac_apply', Set.indicator, identity_inversions,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le)]

/-- A five-cycle visits the marked heads 0, 1, 3 in that order,
skipping unmarked vertices even across the return to 0. -/
theorem next_marked_path_small :
    let σ : Equiv.Perm (Fin 5) :=
      (((Equiv.swap 0 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 4)
    let heads : Fin 3 → Fin 5 := ![0, 3, 1]
    (nextMarkedPath σ heads 0, nextMarkedPath σ heads 1, nextMarkedPath σ heads 2) =
      (2, 0, 1) := by
  decide

end LuceCycles.Sanity
