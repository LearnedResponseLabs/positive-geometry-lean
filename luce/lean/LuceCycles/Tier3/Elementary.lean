-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier3.Targets
import LuceCycles.Tier1.Proofs
import LuceCycles.Tier2.Instances

open Filter MeasureTheory Equiv Equiv.Perm
open scoped BigOperators Topology

namespace LuceCycles.Tier3

theorem width_one_le {d : ℝ} (hd : slopeRange d) : 1 ≤ width d := by
  simpa only [width, inv_one] using inv_anti₀ hd.1 hd.2

theorem width_sq (d : ℝ) : width d ^ 2 = (d ^ 2)⁻¹ := inv_pow d 2

theorem largest_from_bounds : Statements.thm_tail → Statements.lem_lb_bounded →
    Statements.lem_lb_w2 → Statements.thm_largest := by
  intro hTail hBounded hW2
  refine ⟨Tier1.thm_largest_a_of_tail hTail, ?_, hW2⟩
  intro d₀ hd₀
  obtain ⟨a, ha, h⟩ := hBounded (width d₀)
  refine ⟨a, ha, fun d arr hd _ hLower => h d arr hd fun n hn => ⟨width_one_le (hd n hn), ?_⟩⟩
  exact inv_anti₀ hd₀.1 (hLower n hn)

theorem cycleLength_pos {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (s : α) : 0 < cycleLength σ s :=
  Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameCycle.rfl⟩⟩

theorem expectedCycle_bounds {n : ℕ} (a : Arrangement) (d : ℝ) (s : Fin n) :
    1 ≤ expectedCycle a d s ∧ expectedCycle a d s ≤ n := by
  have hLower : ∀ σ : Perm (Fin n), (1 : ℝ) ≤ cycleLength σ s :=
    fun σ => by exact_mod_cast cycleLength_pos σ s
  have hUpper : ∀ σ : Perm (Fin n), (cycleLength σ s : ℝ) ≤ n := fun σ => by
    exact_mod_cast (Finset.card_le_univ (markedCycle σ s)).trans_eq (Fintype.card_fin n)
  constructor
  · simpa [expectedCycle] using
      (integral_mono (μ := permLaw n a d) Integrable.of_finite Integrable.of_finite hLower)
  · simpa [expectedCycle] using
      (integral_mono (μ := permLaw n a d) Integrable.of_finite Integrable.of_finite hUpper)

theorem expectedCycle_sum {n : ℕ} (a : Arrangement) (d : ℝ) (s : Fin n) :
    expectedCycle a d s = ∑ t : Fin n, chance (permLaw n a d) {σ | t ∈ markedCycle σ s} := by
  classical
  let E (t : Fin n) : Set (Perm (Fin n)) := {σ | t ∈ markedCycle σ s}
  unfold expectedCycle
  change (∫ σ, (cycleLength σ s : ℝ) ∂permLaw n a d) = ∑ t, chance (permLaw n a d) (E t)
  simp_rw [← Tier1.integral_event (MeasurableSet.of_discrete : MeasurableSet (E _))]
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  congr 1
  ext σ
  simp only [cycleLength, markedCycle, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter, E, Set.indicator, Set.mem_setOf_eq,
    Finset.mem_filter, Finset.mem_univ, true_and]
  push_cast
  rfl

theorem scale_from_bounds : Statements.lem_bounded_spectrum → Statements.lem_bands →
    Statements.lem_forward → Statements.lem_comparison → Statements.lem_fixed_width →
    Statements.thm_scale := by
  intro hSpectrum hBands hForward hCompare hFixed
  obtain ⟨c₁, hc₁, h₁⟩ := hSpectrum 20
  obtain ⟨c₂, W₀, hc₂, h₂⟩ := hBands
  obtain ⟨W₁, C₁, _, hC₁, h₃⟩ := hForward
  obtain ⟨_, _, C₂, W₂, _, _, hC₂, _, h₄⟩ := hCompare
  obtain ⟨C₃, h₅⟩ := hFixed (max W₁ W₂)
  let a := min 1 (min c₁ (min (c₂ ^ 2) ((max 1 W₀) ^ 2)⁻¹))
  let A := max 1 (max C₁ (max C₂ C₃))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := min_le_left _ _
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨a, A, ha, ha₁.trans hA, fun arr n d s hn hd => ?_⟩
  rw [← width_sq]
  have hw := width_one_le hd
  have hw₂ : 1 ≤ width d ^ 2 := by nlinarith
  have hsize : 0 ≤ min (width d ^ 2) (n : ℝ) := le_min (sq_nonneg _) (Nat.cast_nonneg _)
  have hb := expectedCycle_bounds arr d s
  by_cases hn₂ : 2 ≤ n
  · constructor
    · by_cases hspan : span n d ≤ 20
      · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hsize).trans
          ((mul_le_mul_of_nonneg_left (min_le_right _ _) hc₁.le).trans (h₁ n d s arr hn₂ hd hspan))
      · by_cases hwidth : W₀ ≤ width d
        · obtain ⟨labels, hl, hp⟩ := h₂ n d s arr hn₂ hd hwidth (le_of_not_ge hspan)
          have ha₂ : a ≤ c₂ ^ 2 := (min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))
          calc
            a * min (width d ^ 2) (n : ℝ) ≤ c₂ ^ 2 * min (width d ^ 2) (n : ℝ) :=
              mul_le_mul_of_nonneg_right ha₂ hsize
            _ ≤ c₂ * (labels.card : ℝ) := by
              rw [min_comm (width d ^ 2), pow_two, mul_assoc]
              exact mul_le_mul_of_nonneg_left hl hc₂.le
            _ ≤ ∑ t ∈ labels, chance (permLaw n arr d) {σ | t ∈ markedCycle σ s} := by
              simpa [mul_comm] using (Finset.sum_le_sum hp)
            _ ≤ expectedCycle arr d s := by
              rw [expectedCycle_sum]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
                Tier1.chance_nonneg _ _
        · have hW : 0 < max 1 W₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have haW : a ≤ ((max 1 W₀) ^ 2)⁻¹ := (min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _))
          calc
            a * min (width d ^ 2) (n : ℝ) ≤ ((max 1 W₀) ^ 2)⁻¹ * (max 1 W₀) ^ 2 := by
              apply mul_le_mul haW _ hsize (by positivity)
              exact (min_le_left _ _).trans
                (pow_le_pow_left₀ (zero_le_one.trans hw)
                  ((le_of_not_ge hwidth).trans (le_max_right _ _)) 2)
            _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ hW.ne')
            _ ≤ expectedCycle arr d s := hb.1
    · rw [mul_min_of_nonneg _ _ (zero_le_one.trans hA)]
      refine le_min ?_ (hb.2.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hA))
      by_cases hwidth : max W₁ W₂ ≤ width d
      · cases arr with
        | fastFirst =>
          obtain ⟨_, _, _, _, h⟩ := h₃ (width d) hw ((le_max_left _ _).trans hwidth)
          have hC : C₁ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
          simpa [width] using
            ((h n s hn₂).2.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg (width d))))
        | fastLast =>
          obtain ⟨_, _, _, _, _, _, _, h⟩ := h₄ n d hn₂ hd
          have hC : C₂ ≤ A := (le_max_left _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _))
          exact ((h ((le_max_right _ _).trans hwidth)).2 s).trans
            (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
      · have hC : C₃ ≤ A := (le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))
        exact (h₅ n s arr d hn₂ hd hw (le_of_not_ge hwidth)).trans
          (hC.trans (le_mul_of_one_le_right (zero_le_one.trans hA) hw₂))
  · have hn₁ : n = 1 := by omega
    have hmin : min (width d ^ 2) (n : ℝ) = 1 := by simp [hn₁, min_eq_right hw₂]
    rw [hmin, mul_one, mul_one]
    exact ⟨ha₁.trans hb.1, hb.2.trans (by simpa [hn₁] using hA)⟩

theorem oddPoints_le_card {n : ℕ} (σ : Perm (Fin n)) : oddPoints σ ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

theorem oddPoints_le_region {n : ℕ} (σ : Perm (Fin n)) (Q : Set (Fin n))
    (hQ : ∀ s, Odd (cycleLength σ s) → s ∈ Q) : oddPoints σ ≤ Q.ncard := by
  rw [Set.ncard_eq_toFinset_card Q Q.toFinite]
  apply Finset.card_le_card
  intro s hs
  exact Q.toFinite.mem_toFinset.mpr (hQ s
    (Nat.odd_iff.mpr (Finset.mem_filter.mp hs).2))

theorem odd_b_from_comparison : Statements.lem_comparison → prop_odd_b := by
  rintro ⟨C₀, c, C, W, _, _, hC, hW, h⟩
  refine ⟨W, max 1 C, hW, zero_lt_one.trans_le (le_max_left _ _), fun n d hn hd hw => ?_⟩
  by_cases hn₂ : 2 ≤ n
  · obtain ⟨μ, hμ, hmap, _, _, _, hregion, hmean⟩ := h n d hn₂ hd
    letI := hμ
    calc
      _ = ∫ ω, (oddPoints ω.1 : ℝ) ∂μ := by
        rw [← hmap]
        exact integral_map measurable_fst.aemeasurable
          (Measurable.of_discrete : Measurable (fun σ : Perm (Fin n) => (oddPoints σ : ℝ))).aestronglyMeasurable
      _ ≤ ∫ ω, ((comparisonRegion ω.2.1 ω.2.2.val).ncard : ℝ) ∂μ := by
        apply integral_mono_ae Integrable.of_finite Integrable.of_finite
        filter_upwards [hregion] with ω hω
        exact_mod_cast oddPoints_le_region ω.1 _ hω.2
      _ ≤ _ := (hmean hw).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · have hn₁ : (n : ℝ) = 1 := by exact_mod_cast (show n = 1 by omega)
    have hi : (∫ σ, (oddPoints σ : ℝ) ∂permLaw n .fastLast d) ≤ n := by
      simpa using integral_mono (μ := permLaw n .fastLast d)
        Integrable.of_finite Integrable.of_finite
        (fun σ => show (oddPoints σ : ℝ) ≤ n by exact_mod_cast oddPoints_le_card σ)
    rw [hn₁] at hi
    have hw₂ : 1 ≤ width d ^ 2 := by nlinarith [width_one_le hd]
    exact hi.trans ((le_max_left (1 : ℝ) C).trans
      (le_mul_of_one_le_right (by positivity) hw₂))

/-- Lemma 10.3 with three marked heads, one fixed edge and a binding deadline. -/
theorem multiswitch_instance : lem_multiswitch_hypotheses := by
  let G := Tier2.emptyGraph 5
  let b (i : Fin 5) : ℕ := if i = 3 then 2 else 5
  let part (_ : Fin 5) : ℕ := 0
  let heads (i : Fin 3) : Fin 5 := ⟨i.val, by omega⟩
  let obs := combineGraphs G ⟨fun u => if u = 4 then some 0 else none⟩
  let π : Perm (Fin 5) := swap 0 4 * swap 1 3
  let σ : Perm (Fin 5) := swap 0 4
  have hcomp (τ : Perm (Fin 5)) (hτ : τ 4 = 0) : τ ∈ completions obs := by
    intro i j h
    by_cases hi : i = 4
    · subst i
      have hj : (0 : Fin 5) = j := by
        simpa [obs, combineGraphs, G, Tier2.emptyGraph] using h
      exact hτ.trans hj
    · simp [obs, combineGraphs, G, Tier2.emptyGraph, hi] at h
  refine ⟨5, 3, b, part, part, G, 4, 0, heads, 0,
    ⟨π, hcomp π (by decide), ?_, rfl⟩, Tier2.emptyGraph_freeLabel 4,
    Tier2.emptyGraph_freeSlot 0, ?_, ?_, ?_, by decide,
    σ, hcomp σ (by decide), rfl, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i
    constructor
    · fin_cases i <;> rfl
    · rfl
  · intro a c h
    change ¬ SameComponent (Tier2.emptyGraph 5) (heads a) (heads c)
    rw [Tier2.emptyGraph_sameComponent]
    exact fun he => h (Fin.ext (congrArg (fun x : Fin 5 => x.val) he))
  · intro j _ _ a
    fin_cases a <;> fin_cases j <;> decide
  · intro h
    exact (by decide : ¬ index (σ 3) ≤ b 3) (h 3)

end LuceCycles.Tier3
