-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Exposure.Proofs
import LuceCycles.TwoPaths.MarkedPaths.Proofs

open Equiv MeasureTheory ProbabilityTheory Set
open LuceCycles.Tier2

namespace LuceCycles.TwoPaths.FiniteCoreProof

open MarkedPaths

variable {n : ℕ} {W : WindowData n} {s₁ : ℕ} {σ : Perm (Fin n)}

theorem node_completions_nonempty (hf : σ ∈ fibre W) (t : ℕ) :
    (deadlineCompletions W.b (windowPart W.arr) W.rows (windowState W σ t)).Nonempty :=
  ⟨σ, Exposure.window_state_completes hf t, hf.2⟩

/-- At a live primary query, eligibility of both heads would give a switch (9.8c, 3488–3492). -/
private theorem live_eligible_heads (hR : 0 < W.R) (hr : WindowRange W s₁)
    (hf : σ ∈ fibre W) (t : Fin (windowQueries W).length) (he : EnteredQuery W σ t.val)
    (hq : ((windowQueries W).get t).2 = none) :
    ({a | ¬ AvoidsHeads W (windowState W σ t.val) a} ∩
      candidates W (windowState W σ t.val) ((windowQueries W).get t)).ncard ≤ 1 := by
  classical
  let G := windowState W σ t.val
  let q := (windowQueries W).get t
  have hs := (schedule_consistency W s₁ σ hR hr hf).2.2 t
  change (match q.2 with | none => _ | some _ => _) at hs
  rw [hq] at hs
  have live := live_paths (range_marks_distinct hr) t.isLt.le (entered_survives he)
  have used (a : Fin n) (ha : a ∈ {a | ¬ AvoidsHeads W G a} ∩ candidates W G q) :
      (openHead G W.mark₁ = some a ∨ openHead G W.mark₂ = some a) ∧
        a ∈ eligibleRows W.b W.rows G 0 (index q.1) := by
    obtain ⟨hh, hc⟩ := ha
    change ¬ (_ ≠ _ ∧ _ ≠ _) at hh
    rw [not_and_or, not_ne_iff, not_ne_iff] at hh
    change a ∈ candidates W G q at hc
    rw [candidates, hq] at hc
    exact ⟨hh, hc⟩
  have no_switch (a b : Fin n)
      (h₁ : openHead G W.mark₁ = some a) (h₂ : openHead G W.mark₂ = some b)
      (ha : a ∈ eligibleRows W.b W.rows G 0 (index q.1))
      (hb : b ∈ eligibleRows W.b W.rows G 0 (index q.1)) : False := by
    obtain ⟨hf₁, hr₁⟩ := head_spec h₁
    obtain ⟨hf₂, hr₂⟩ := head_spec h₂
    exact live.2.2 ⟨a, b, hr₁, hf₁, hr₂, hf₂, ha.1.trans hb.1.symm, fun r hp hfree =>
      let bound := hs.2.2.2.1 r (hp.trans ha.1) hfree
      ⟨bound.trans ha.2.2, bound.trans hb.2.2⟩⟩
  apply (Set.ncard_le_one_iff).mpr
  intro a b ha hb
  obtain ⟨ha | ha, hca⟩ := used a ha
  · obtain ⟨hb | hb, hcb⟩ := used b hb
    · exact Option.some.inj (ha.symm.trans hb)
    · exact (no_switch a b ha hb hca hcb).elim
  · obtain ⟨hb | hb, hcb⟩ := used b hb
    · exact (no_switch b a hb ha hcb hca).elim
    · exact Option.some.inj (ha.symm.trans hb)

theorem interval_answer_mass : LiveIntervalAnswerBound := by
  classical
  intro n W s₁ j σ π hR hw hp _ hr hf hπ hj hg hu qs M₂ start finish H₀ heads hs hroot
    t ht htf he hret H q ν
  have hw₀ : 0 < W.w := by linarith
  cases hq : q.2 with
  | none =>
    have hcount := live_eligible_heads hR hr hπ t he hq
    have havoid := avoidance_bound W s₁ π t hR hw₀ hr hπ he
      {a | ¬ AvoidsHeads W H a} 1 hcount
    have lower : (1 - 20 / (19 * W.w)) ≤ chance ν {π' | AvoidsHeads W H (answer π' q)} := by
      simpa only [mem_setOf_eq, not_not, Nat.cast_one, mul_one] using havoid
    have hpref : 1 - 40 / (19 * W.w) ≤ 1 - 20 / (19 * W.w) := by
      have hden : 0 ≤ 19 * W.w := by positivity
      linarith [div_le_div_of_nonneg_right (show (20 : ℝ) ≤ 40 by norm_num) hden]
    simp only [answerFactor, AllowedAnswer, hq]
    split
    · exact hpref.trans lower
    · exact lower
  | some i =>
    by_cases hpres : IsPrescription heads q
    · simpa only [answerFactor, AllowedAnswer, hq, if_pos hpres, hpres, if_true, true_implies] using
        (singleton_answer_bound W s₁ π t hR hw₀ hp hr hπ he)
    · haveI : IsProbabilityMeasure ν :=
        isProbabilityMeasure_uniformOn (Set.toFinite _) (node_completions_nonempty hπ t.val)
      simp [answerFactor, AllowedAnswer, hq, hpres, chance]

end LuceCycles.TwoPaths.FiniteCoreProof
