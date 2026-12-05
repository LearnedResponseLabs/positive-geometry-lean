-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.FiniteCore.Answers
import LuceCycles.TwoPaths.ExceptionalEvents.WindowGeometry
import Mathlib.Algebra.BigOperators.Intervals

open Equiv Set
open scoped BigOperators

namespace LuceCycles.TwoPaths.FiniteCoreProof

open MarkedPaths

variable {n : ℕ} {W : WindowData n} {s₁ : ℕ} {σ : Perm (Fin n)}

theorem one_head_factor_mem (hw : 3 ≤ W.w) : 1 - 20 / (19 * W.w) ∈ Icc (0 : ℝ) 1 := by
  have h : 0 < 19 * W.w := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_one h).mpr (by linarith)),
    sub_le_self _ (div_nonneg (by norm_num) h.le)⟩

theorem two_head_factor_mem (hw : 3 ≤ W.w) : 1 - 40 / (19 * W.w) ∈ Icc (0 : ℝ) 1 := by
  have h : 0 < 19 * W.w := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_one h).mpr (by linarith)),
    sub_le_self _ (div_nonneg (by norm_num) h.le)⟩

theorem answer_factor_mem (hw : 3 ≤ W.w) (hp : 0 < W.p₀) (hp₂ : W.p₀ ≤ 2)
    (heads : List (Fin n)) (j M₂ : ℕ) (q : WindowQuery n) :
    answerFactor W heads j M₂ q ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold answerFactor
  cases q.2 <;> dsimp only
  · split
    · exact two_head_factor_mem hw
    · exact one_head_factor_mem hw
  · split
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨zero_le_one, le_rfl⟩

theorem interval_bound_mem (hw : 3 ≤ W.w) (hp : 0 < W.p₀) (hp₂ : W.p₀ ≤ 2) :
    intervalBound W.arr W.p₀ W.w (primaryLength W.w) (secondaryLength W.arr W.w) ∈
      Icc (0 : ℝ) 1 := by
  obtain ⟨a₀, a₁⟩ := one_head_factor_mem (W := W) hw
  obtain ⟨b₀, b₁⟩ := two_head_factor_mem (W := W) hw
  have c₀ : 0 ≤ W.p₀ / 2 := by linarith
  have c₁ : W.p₀ / 2 ≤ 1 := by linarith
  unfold intervalBound
  dsimp only
  split
  · exact ⟨pow_nonneg a₀ _, pow_le_one₀ a₀ a₁⟩
  · exact ⟨mul_nonneg (mul_nonneg (pow_nonneg c₀ _) (pow_nonneg b₀ _)) (pow_nonneg a₀ _),
      mul_le_one₀
        (mul_le_one₀ (pow_le_one₀ c₀ c₁) (pow_nonneg b₀ _) (pow_le_one₀ b₀ b₁))
        (pow_nonneg a₀ _) (pow_le_one₀ a₀ a₁)⟩

noncomputable def slotFactor (W : WindowData n) (heads : List (Fin n)) (j t : ℕ) : ℝ :=
  if h : t < (windowQueries W).length then
    answerFactor W heads j (secondaryLength W.arr W.w) ((windowQueries W).get ⟨t, h⟩)
  else 1

private theorem primary_slots_le (W : WindowData n) {l u : ℕ} {S : Finset ℕ}
    (hS : ∀ t ∈ S, ∃ h : t < (windowQueries W).length,
      let q := (windowQueries W).get ⟨t, h⟩
      q.2 = none ∧ l < index q.1 ∧ index q.1 ≤ u) :
    S.card ≤ u - l := by
  let rank (t : ℕ) := ((windowQueries W)[t]?).map (fun q => index q.1)
  have hrank {t : ℕ} (h : t < (windowQueries W).length) :
      (rank t).getD 0 = index ((windowQueries W).get ⟨t, h⟩).1 := by
    simp [rank, List.getElem?_eq_getElem h]
  have hle := Finset.card_le_card_of_injOn
    (t := Finset.Ioc l u) (fun t => (rank t).getD 0)
    (fun t ht => by
      obtain ⟨h, _, hl, hu⟩ := hS t ht
      change (rank t).getD 0 ∈ Finset.Ioc l u
      rw [hrank h]
      exact Finset.mem_Ioc.mpr ⟨hl, hu⟩)
    (by
      intro t ht v hv he
      obtain ⟨h, hq, _, _⟩ := hS t ht
      obtain ⟨h', hq', _, _⟩ := hS v hv
      change (rank t).getD 0 = (rank v).getD 0 at he
      rw [hrank h, hrank h'] at he
      have eq := Prod.ext (window_index_injective he) (hq.trans hq'.symm)
      exact congrArg Fin.val ((window_queries_nodup W).injective_get eq))
  simpa only [Nat.card_Ioc] using hle

private theorem prescription_slots_le (hR : 0 < W.R) (hr : WindowRange W s₁) (hf : σ ∈ fibre W)
    (G : PartialGraph n) {S : Finset ℕ}
    (hS : ∀ t ∈ S, ∃ h : t < (windowQueries W).length,
      IsPrescription (originalSecondaryHeads W G) ((windowQueries W).get ⟨t, h⟩)) :
    S.card ≤ 2 := by
  let heads := originalSecondaryHeads W G
  let row (t : ℕ) := ((windowQueries W)[t]?).bind Prod.snd
  have hrow {t : ℕ} (h : t < (windowQueries W).length) :
      row t = ((windowQueries W).get ⟨t, h⟩).2 := by
    simp [row, List.getElem?_eq_getElem h]
  classical
  have hle := Finset.card_le_card_of_injOn (t := heads.toFinset.image some) row
    (fun t ht => by
      obtain ⟨h, i, hi, he⟩ := hS t ht
      rw [hrow h, he]
      exact Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr hi, rfl⟩)
    (by
      intro t ht u hu he
      obtain ⟨h, i, _, hi⟩ := hS t ht
      obtain ⟨h', _, _, _⟩ := hS u hu
      change row t = row u at he
      rw [hrow h, hrow h', hi] at he
      exact congrArg Fin.val (secondary_slot_unique schedule_consistency hR hr hf hi he.symm))
  exact ((hle.trans Finset.card_image_le).trans (List.toFinset_card_le heads)).trans
    (original_secondary_length G)

/-- Charge at most the two original secondary heads and the primary ranks
  in each part of the good interval (9.8c, 3501–3507 and 3533–3540). -/
theorem interval_product_le (hR : 0 < W.R) (hw : 3 ≤ W.w) (hp : 0 < W.p₀) (hp₂ : W.p₀ ≤ 2)
    (hr : WindowRange W s₁) (hf : σ ∈ fibre W) {j : ℕ}
    (hj : j ∈ startCuts (W.s₂ - W.R) W.N (intervalLength W.arr W.w)) (G : PartialGraph n) :
    let start := cutDepth (windowQueries W) j
    let finish := cutDepth (windowQueries W) (j - intervalLength W.arr W.w)
    intervalBound W.arr W.p₀ W.w (primaryLength W.w) (secondaryLength W.arr W.w) ≤
      ∏ t ∈ Finset.Ico start finish, slotFactor W (originalSecondaryHeads W G) j t := by
  classical
  intro start finish
  let qs := windowQueries W
  let M₁ := primaryLength W.w
  let M₂ := secondaryLength W.arr W.w
  let heads := originalSecondaryHeads W G
  let slots := Finset.Ico start finish
  let primaryPrefix (t : ℕ) := ∃ h : t < qs.length, qs[t].2 = none ∧ j - M₂ < index qs[t].1
  let suffix (t : ℕ) := ∃ h : t < qs.length, qs[t].2 = none ∧ index qs[t].1 ≤ j - M₂
  let prescribed (t : ℕ) := ∃ h : t < qs.length, IsPrescription heads qs[t]
  let a : ℝ := 1 - 20 / (19 * W.w)
  let b : ℝ := 1 - 40 / (19 * W.w)
  let c : ℝ := W.p₀ / 2
  have hfin : finish ≤ qs.length := cut_depth_le_length _ _
  have jlen : M₁ + M₂ ≤ j := (start_cut_bounds hr hj).2.2.2
  have slotRanks {t : ℕ} (ht : t ∈ slots) (ht' : t < qs.length) :
      j - (M₁ + M₂) < index qs[t].1 ∧ index qs[t].1 ≤ j := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ht
    exact ⟨(depth_query_iff _ ⟨t, ht'⟩).mp hhi,
      Nat.le_of_not_gt fun h => (Nat.not_lt.mpr hlo) ((depth_query_iff _ ⟨t, ht'⟩).mpr h)⟩
  have hpre : (slots.filter primaryPrefix).card ≤ M₂ := by
    have h := primary_slots_le W (l := j - M₂) (u := j) (S := slots.filter primaryPrefix) (by
      intro t ht
      obtain ⟨ht, h, hq, hl⟩ := Finset.mem_filter.mp ht
      exact ⟨h, hq, hl, (slotRanks ht h).2⟩)
    omega
  have hsuf : (slots.filter suffix).card ≤ M₁ := by
    have h := primary_slots_le W (l := j - (M₁ + M₂)) (u := j - M₂)
      (S := slots.filter suffix) (by
        intro t ht
        obtain ⟨ht, h, hq, hu⟩ := Finset.mem_filter.mp ht
        exact ⟨h, hq, (slotRanks ht h).1, hu⟩)
    omega
  have hpres : (slots.filter prescribed).card ≤ 2 :=
    prescription_slots_le hR hr hf G (fun t ht => (Finset.mem_filter.mp ht).2)
  have heq : (∏ t ∈ slots, slotFactor W heads j t) =
      c ^ (slots.filter prescribed).card * b ^ (slots.filter primaryPrefix).card *
        a ^ (slots.filter suffix).card := by
    calc
      _ = ∏ t ∈ slots,
          (if prescribed t then c else 1) * (if primaryPrefix t then b else 1) *
            (if suffix t then a else 1) := by
        apply Finset.prod_congr rfl
        intro t ht
        have ht' := (Finset.mem_Ico.mp ht).2.trans_le hfin
        have hb' : t < (windowQueries W).length := ht'
        rw [slotFactor, dif_pos hb']
        change answerFactor W heads j M₂ qs[t] = _
        cases hq : qs[t].2 with
        | none =>
          have hn : ¬ IsPrescription heads qs[t] := by simp [IsPrescription, hq]
          by_cases hjq : j - M₂ < index qs[t].1
          · simp [answerFactor, primaryPrefix, suffix, prescribed, ht', hq, hn, a, b, M₂, hjq,
              Nat.not_le_of_gt hjq]
          · simp [answerFactor, primaryPrefix, suffix, prescribed, ht', hq, hn, a, b, M₂, hjq,
              Nat.le_of_not_gt hjq]
        | some i =>
          simp [answerFactor, primaryPrefix, suffix, prescribed, ht', hq, c]
      _ = _ := by
        have factor (P : ℕ → Prop) [DecidablePred P] (x : ℝ) :
            (∏ t ∈ slots, if P t then x else 1) = x ^ (slots.filter P).card := by
          rw [Finset.prod_ite (p := P) (fun _ => x) (fun _ => 1)]
          simp
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          factor prescribed c, factor primaryPrefix b, factor suffix a]
  obtain ⟨a₀, a₁⟩ := one_head_factor_mem (W := W) hw
  obtain ⟨b₀, b₁⟩ := two_head_factor_mem (W := W) hw
  have c₀ : 0 ≤ c := by dsimp [c]; linarith
  have c₁ : c ≤ 1 := by dsimp [c]; linarith
  change _ ≤ ∏ t ∈ slots, slotFactor W heads j t
  rw [heq]
  unfold intervalBound
  dsimp only
  split
  · rename_i ha
    have hz : M₂ = 0 := by simp [M₂, secondaryLength, ha]
    have hpp : slots.filter prescribed = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      rintro t _ ⟨_, _, hi, _⟩
      simp [heads, originalSecondaryHeads, ha] at hi
    have hcp : (slots.filter primaryPrefix).card = 0 := by omega
    simp only [hpp, hcp, Finset.card_empty, pow_zero, mul_one, one_mul]
    exact pow_le_pow_of_le_one a₀ a₁ hsuf
  · exact mul_le_mul
      (mul_le_mul (pow_le_pow_of_le_one c₀ c₁ hpres)
        (pow_le_pow_of_le_one b₀ b₁ hpre) (pow_nonneg b₀ _) (pow_nonneg c₀ _))
      (pow_le_pow_of_le_one a₀ a₁ hsuf) (pow_nonneg a₀ _)
      (mul_nonneg (pow_nonneg c₀ _) (pow_nonneg b₀ _))

end LuceCycles.TwoPaths.FiniteCoreProof
