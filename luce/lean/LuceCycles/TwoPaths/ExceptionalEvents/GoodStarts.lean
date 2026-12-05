-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Filter MeasureTheory
open scoped Classical

namespace LuceCycles.TwoPaths

/-- The expected count of measurable events in a finite list is the sum of their masses. -/
private theorem integral_filter_count {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : ι → Set Ω) (meas : ∀ i, MeasurableSet (E i))
    (xs : List ι) :
    let count := fun x : Ω => ((xs.filter (fun i => decide (x ∈ E i))).length : ℝ)
    Integrable count μ ∧ (∫ x, count x ∂μ) = (xs.map fun i => μ.real (E i)).sum := by
  classical
  induction xs with
  | nil => simp
  | cons i xs ih =>
    dsimp only at ih ⊢
    let f : Ω → ℝ := (E i).indicator (fun _ => 1)
    have hf : Integrable f μ := (integrable_const _).indicator (meas i)
    have hcount :
        (fun x : Ω => (((i :: xs).filter (fun j => decide (x ∈ E j))).length : ℝ)) =
          f + (fun x : Ω => ((xs.filter (fun j => decide (x ∈ E j))).length : ℝ)) := by
      funext x
      by_cases hx : x ∈ E i <;> simp [f, hx, add_comm]
    rw [hcount, integral_add' hf ih.1, ih.2]
    refine ⟨hf.add ih.1, ?_⟩
    have hfi : (∫ x, f x ∂μ) = μ.real (E i) := integral_indicator_one (meas i)
    rw [hfi]
    rfl

private theorem chance_half_bad {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : ι → Set Ω) (xs : List ι) (ε : ℝ)
    (hε : 0 ≤ ε) (hmass : ∀ i ∈ xs, chance μ (E i) ≤ ε) :
    chance μ {x | (xs.length : ℝ) / 2 <
      ((xs.filter (fun i => decide (x ∈ E i))).length : ℝ)} ≤ 2 * ε := by
  classical
  by_cases hz : xs.length = 0
  · simp [List.length_eq_zero_iff.mp hz, chance]
    positivity
  let A := fun i => toMeasurable μ (E i)
  have hsum : (xs.map fun i => μ.real (A i)).sum ≤ (xs.length : ℝ) * ε := by
    clear hz
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have hi : μ.real (A i) ≤ ε := by
        simpa [A, measureReal_def, measure_toMeasurable, chance] using hmass i (by simp)
      have hrest := ih (fun j hj => hmass j (by simp [hj]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      linarith
  let f := fun x : Ω => ((xs.filter (fun i => decide (x ∈ A i))).length : ℝ)
  have hIntegral := integral_filter_count μ A (fun i => measurableSet_toMeasurable μ (E i)) xs
  have hmono : chance μ {x | (xs.length : ℝ) / 2 <
      ((xs.filter (fun i => decide (x ∈ E i))).length : ℝ)} ≤
      μ.real {x | (xs.length : ℝ) / 2 ≤ f x} := by
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro x hx
    let p := fun i => decide (x ∈ E i)
    let q := fun i => decide (x ∈ A i)
    have he : (xs.filter q).filter p = xs.filter p := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro i _
      by_cases hi : x ∈ E i
      · have ha : x ∈ A i := subset_toMeasurable μ (E i) hi
        simp [p, q, hi, ha]
      · simp [p, hi]
    have hlen := List.length_filter_le p (xs.filter q)
    rw [he] at hlen
    have hlenR : ((xs.filter p).length : ℝ) ≤ (xs.filter q).length := Nat.cast_le.mpr hlen
    exact (le_of_lt (show (xs.length : ℝ) / 2 < (xs.filter p).length from hx)).trans hlenR
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun x => Nat.cast_nonneg ((xs.filter (fun i =>
      decide (x ∈ A i))).length))) hIntegral.1 ((xs.length : ℝ) / 2)
  rw [hIntegral.2] at hmarkov
  have hpos : 0 < (xs.length : ℝ) / 2 := by positivity
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ ((xs.length : ℝ) / 2) * μ.real {x | (xs.length : ℝ) / 2 ≤ f x} :=
      mul_le_mul_of_nonneg_left hmono hpos.le
    _ ≤ (xs.length : ℝ) * ε := hmarkov.trans hsum
    _ = _ := by ring

private theorem length_le_good_low_bad {ι : Type*} (xs : List ι)
    (good low : ι → Prop) [DecidablePred good] [DecidablePred low] :
    xs.length ≤ (xs.filter (fun i => decide (good i))).length +
      (xs.filter (fun i => decide (low i))).length +
      (xs.filter (fun i => !decide (low i) && !decide (good i))).length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    by_cases hg : good i <;> by_cases hl : low i <;>
      simp [hg, hl] <;> omega

private theorem start_cut_bounds {n s R N L j : ℕ} {arr : Arrangement}
    (hrange : ∀ a : ℤ, (s : ℤ) - R - N ≤ a → a ≤ (s : ℤ) + R → SupplyRange arr n R a)
    (hj : j ∈ startCuts (s - R) N L) : 0 < j ∧ j ≤ n := by
  have hstart := hrange ((s : ℤ) - R - N) (le_refl _) (by omega)
  have hlo : 0 ≤ (s : ℤ) - R - N := by
    unfold SupplyRange at hstart
    split at hstart <;> have := hstart.1 <;> omega
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
  have hk' := List.mem_range.mp hk
  have hL : 0 < L := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hk'
  have hmul : k * L < N := by
    exact (Nat.mul_lt_mul_of_pos_right hk' hL).trans_le (Nat.div_mul_le_self N L)
  have hjrange := hrange (((s - R - k * L : ℕ) : ℤ)) (by omega) (by omega)
  exact ⟨by omega, by have := hjrange.2; omega⟩

private theorem not_goodStart_iff_deviation {n : ℕ} (arr : Arrangement) (d : ℝ)
    (j : Fin n) (tx : DeadlineSample n) :
    ¬ GoodStart arr (deadlinesFrom (deadlineObservation tx)) (primaryLength (width d))
      (index j) ↔ earlyDeadlineDeviation arr d j tx := by
  unfold GoodStart earlyDeadlineDeviation primaryLength
  push Not
  constructor <;> rintro ⟨i, hi, hj, hb⟩ <;> exact ⟨i, hi, hj, by omega⟩

/-- Lemma 10.6, Step 5. Markov's inequality after discarding the low starting cuts. -/
theorem good_start_count_bound : GoodStartsMarkov := by
  classical
  intro A₂ B₁ K C c' hC hclock d c arr hcritical
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  intro s
  dsimp only
  intro Rng discard
  let w := width (d (k + 1))
  let M := primaryLength w
  let R := windowR K (d (k + 1))
  let N := windowLength w
  let L := intervalLength arr w
  let xs := startCuts (s - R) N L
  let μ := deadlineLaw (k + 1) arr (d (k + 1))
  let ε := C * Real.rpow w (-(1 / 3 : ℝ)) + C * Real.exp (-c' * w)
  let low := fun j : ℕ => (j : ℝ) - M < B₁ * w
  let good := fun (tx : DeadlineSample (k + 1)) (j : ℕ) =>
    GoodStart arr (deadlinesFrom (deadlineObservation tx)) M j
  let E := fun j => {tx | ¬ low j ∧ ¬ good tx j}
  have hslope := hcritical.2.1 (k + 1) (by omega)
  have hε : 0 ≤ ε := by
    have : 0 < w := inv_pos.mpr hslope.1
    dsimp [ε]
    positivity
  have hmass (j : ℕ) (hj : j ∈ xs) : chance μ (E j) ≤ ε := by
    by_cases hl : low j
    · simp [E, hl, chance, hε]
    obtain ⟨hjpos, hjle⟩ := start_cut_bounds Rng hj
    let r : Fin (k + 1) := ⟨j - 1, by omega⟩
    have hr : index r = j := by simp [index, r]; omega
    have hlow : B₁ * w ≤ (index r : ℝ) - M := by
      rw [hr]
      exact le_of_not_gt hl
    have hbound := (hclock.1 (k + 1) (d (k + 1)) arr (by omega) hslope).2.2.2 r hlow
    have hE : E j = earlyDeadlineDeviation arr (d (k + 1)) r := by
      ext tx
      change (¬ low j ∧ ¬ good tx j) ↔ earlyDeadlineDeviation arr (d (k + 1)) r tx
      rw [and_iff_right hl, ← hr]
      exact not_goodStart_iff_deviation arr (d (k + 1)) r tx
    rw [hE]
    exact hbound
  refine (measureReal_mono ?_).trans (chance_half_bad μ E xs ε hε hmass)
  intro tx htx
  have hlen : xs.length = N / L := by simp [xs, startCuts]
  have hclass := length_le_good_low_bad xs (good tx) low
  have hfilters : (xs.filter (fun j => !decide (low j) && !decide (good tx j))) =
      xs.filter (fun j => @decide (tx ∈ E j) (Classical.propDecidable _)) := by
    apply List.filter_congr
    intro j _
    by_cases hg : good tx j <;> by_cases hl : low j <;> simp [E, hg, hl]
  rw [hfilters] at hclass
  have hclassR := Nat.cast_le (α := ℝ) |>.mpr hclass
  push_cast at hclassR
  change (((xs.flatMap fun j : ℕ => [(j : ℝ)]).filter
    (fun j : ℝ => decide (j - M < B₁ * w))).length ≤ 3) at discard
  rw [← List.map_eq_flatMap, List.filter_map, List.length_map] at discard
  have hdiscard : (xs.filter (fun j => decide (low j))).length ≤ (3 : ℕ) := discard
  have hlow : ((xs.filter (fun j => decide (low j))).length : ℝ) ≤ (3 : ℕ) :=
    Nat.cast_le.mpr hdiscard
  norm_num only [Nat.cast_ofNat] at hlow
  change ((xs.filter (fun j => decide (good tx j))).length : ℝ) < (N / L : ℕ) / 2 - 3 at htx
  change (xs.length : ℝ) / 2 <
    ((xs.filter (fun j => @decide (tx ∈ E j) (Classical.propDecidable _))).length : ℝ)
  rw [← hlen] at htx
  linarith

end LuceCycles.TwoPaths
