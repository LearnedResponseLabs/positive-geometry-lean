-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets
import LuceCycles.TwoPaths.Wrapper
import LuceCycles.TwoPaths.InitialLaw.Proofs
import LuceCycles.TwoPaths.Exposure.Proofs
import LuceCycles.TwoPaths.ExceptionalEvents.Proofs
import LuceCycles.TwoPaths.Assembly.FibreAverage

open Filter MeasureTheory
open scoped Topology

namespace LuceCycles.TwoPaths

open Assembly

private theorem exceptional_mass_le {n : ℕ} {A₂ B₁ K d p₀ a m : ℝ}
    (W : WindowData n) {s₁ : ℕ} (hrange : WindowRange W s₁) (hd : slopeRange d)
    (hR : 2 ≤ W.R) (hRd : W.R = windowR K d) (hw : W.w = width d) (hp : W.p₀ ≤ p₀)
    (hcount :
      chance (deadlineLaw n W.arr d) {tx |
        (goodStartCount (observedWindow W (rankMap tx.1)
          (deadlinesFrom (deadlineObservation tx))) : ℝ) < a} ≤ m) :
    chance (deadlineLaw n W.arr d) {tx | rankMap tx.1 ∈ exceptionalWindow a
      (observedWindow W (rankMap tx.1) (deadlinesFrom (deadlineObservation tx)))} ≤
      1 - chance (deadlineLaw n W.arr d) (GoodEvent W.arr A₂ B₁ K d p₀) + m := by
  let μ := deadlineLaw n W.arr d
  let G := GoodEvent (n := n) W.arr A₂ B₁ K d p₀
  let B := {tx : DeadlineSample n |
    respectsDeadlines (deadlinesFrom (deadlineObservation tx)) (rankMap tx.1) ∧
    failedTests (observedWindow W (rankMap tx.1) (deadlinesFrom (deadlineObservation tx)))
      (rankMap tx.1)}
  let M := {tx : DeadlineSample n | (goodStartCount
    (observedWindow W (rankMap tx.1) (deadlinesFrom (deadlineObservation tx))) : ℝ) < a}
  have hB : MeasurableSet B :=
    measurable_clock_event (fun π b => respectsDeadlines b π ∧ failedTests (observedWindow W π b) π)
  have hdisjoint : G ⊆ Bᶜ := by
    intro tx hgood hbad
    obtain ⟨hadm, hbad⟩ := hbad
    let V := observedWindow W (rankMap tx.1) (deadlinesFrom (deadlineObservation tx))
    have hu : UpperDeadlines V.arr V.R (secondaryLength V.arr V.w) V.b := by
      change UpperDeadlines W.arr W.R (secondaryLength W.arr W.w)
        (deadlinesFrom (deadlineObservation tx))
      rw [hRd, hw]
      exact hgood.2.2.2.2.1
    have ht := tests_pass_of_good_given schedule_consistency V s₁ A₂ B₁ K d p₀ tx
      hR hd hrange hRd hw hp rfl rfl hadm hgood
    exact hbad.elim (fun hn => hn hu) ht
  have hmass := Tier1.chance_mono μ hdisjoint
  rw [chance_complement μ hB] at hmass
  calc
    _ ≤ chance μ (B ∪ M) := Tier1.chance_mono μ
      (fun _ hx => hx.2.elim (fun hb => Or.inl ⟨hx.1, hb⟩) Or.inr)
    _ ≤ chance μ B + chance μ M := measureReal_union_le B M
    _ ≤ _ := by linarith

/-- Lemma 10.6, with the error uniform in the marks (lines 3301–3322 and 3542–3553). -/
theorem two_paths_core : TwoPathsCore := by
  intro A₂ B₁ K C c' p₀ hA₂ hB₁ hK hC hc' hp₀ fibres clocks supply d c arr hc
  let p := min p₀ 2
  have hp : 0 < p := lt_min hp₀ (by norm_num)
  have hp₂ : p ≤ 2 := min_le_right _ _
  have hpp₀ : p ≤ p₀ := min_le_left _ _
  let w := fun k : ℕ => width (d (k + 1))
  let R := fun k : ℕ => windowR K (d (k + 1))
  let N := fun k => windowLength (w k)
  let length := fun k => intervalLength arr (w k)
  let η := fun k => Real.rpow (w k) (-(4 / 5 : ℝ))
  let a := fun k => ((N k / length k : ℕ) / 2 - 3 : ℝ)
  let μ := fun k : ℕ => deadlineLaw (k + 1) arr (d (k + 1))
  let G := fun k : ℕ => GoodEvent (n := k + 1) arr A₂ B₁ K (d (k + 1)) p₀
  let m := fun k => 2 * (C * Real.rpow (w k) (-(1 / 3 : ℝ)) + C * Real.exp (-c' * w k))
  let merger := fun k => mergerBound arr p (w k) (N k) (R k)
  let survival := fun k => Real.exp (-(a k * η k))
  let e := fun k => (1 - chance (μ k) (G k)) + m k + (merger k + survival k)
  obtain ⟨hw, _, _, _, hmerger, hδ, hrate, hlow⟩ :=
    two_paths_asymptotics K B₁ p hK hB₁ hp d c arr hc
  have hwide : Tendsto w atTop atTop := hw
  have hR : ∀ᶠ k in atTop, 2 ≤ R k := eventually_large_radius hwide hK
  have hcount : ∀ᶠ k in atTop, ∀ s₂ : ℕ,
      (∀ j : ℤ, (s₂ : ℤ) - R k - N k ≤ j → j ≤ (s₂ : ℤ) + R k →
        SupplyRange arr (k + 1) (R k) j) →
      chance (μ k) {tx | ((goodCuts arr (deadlinesFrom (deadlineObservation tx))
          (primaryLength (w k)) (startCuts (s₂ - R k) (N k) (length k))).length : ℝ) < a k}
        ≤ m k := by
    filter_upwards [good_starts_markov A₂ B₁ K C c' hC clocks d c arr hc, hlow] with k hm hl
    exact fun s₂ hs₂ => hm s₂ hs₂ (hl s₂ hs₂)
  obtain ⟨cutoff, hcutoff⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℕ)).and ((hwide.eventually_ge_atTop 3).and
      (hR.and (hδ.and hcount))))
  have hG : Tendsto (fun k => chance (μ k) (G k)) atTop (𝓝 1) :=
    good_event_high_probability clocks supply hc
  have hm : Tendsto m atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hwide
    have hexp := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop hc' hwide))
    simpa [m, Function.comp_def, neg_mul] using ((hpow.const_mul C).add (hexp.const_mul C)).const_mul 2
  have hsurvival : Tendsto survival atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hrate)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hG).add hm).add (hmerger.add hsurvival)
  have hslope (k : ℕ) : slopeRange (d (k + 1)) := hc.2.1 _ (Nat.succ_pos k)
  refine ⟨fun k => if cutoff ≤ k then e k else 1, ?_, ?_, ?_⟩
  · intro k
    change 0 ≤ if cutoff ≤ k then e k else 1
    split_ifs
    · have hwpos : 0 < w k := inv_pos.mpr (hslope k).1
      have hprob := Tier1.chance_le_one (μ k) (G k)
      have hn := merger_bound_nonnegative arr hp hwpos (N k) (R k)
      have hmpos : 0 ≤ m k :=
        mul_nonneg (by norm_num) (add_nonneg
          (mul_nonneg hC.le (Real.rpow_nonneg hwpos.le _))
          (mul_nonneg hC.le (Real.exp_pos _).le))
      exact add_nonneg (add_nonneg (sub_nonneg.mpr hprob) hmpos)
        (add_nonneg hn (Real.exp_pos _).le)
    · exact zero_le_one
  · exact he.congr' (by filter_upwards [eventually_ge_atTop cutoff] with k hk; simp [hk])
  · intro k v₁ v₂ s₁ s₂
    dsimp only
    intro h₁ h₂ hlt hsep hr₁ hr₂
    by_cases hk : cutoff ≤ k
    · obtain ⟨hn, hwk, hRk, hδk, hcountk⟩ := hcutoff k hk
      let W : WindowData (k + 1) :=
        ⟨arr, fun _ => 0, fun _ => 0, v₁, v₂, s₂, R k, N k, w k, p⟩
      have hrange : WindowRange W s₁ := ⟨h₁, h₂, hlt, hsep, hr₁, hr₂⟩
      have hmain := bound_after_averaging (a := a k) (η := η k) W
        (fibres (k + 1) arr (d (k + 1)) (by omega) (hslope k))
        (by change 0 < R k; omega) hwk hp hp₂ hrange
        (Real.rpow_nonneg (by linarith : 0 ≤ w k) (-(4 / 5 : ℝ))) hδk.1 hδk.2
      have hbad := exceptional_mass_le (A₂ := A₂) (B₁ := B₁) (a := a k) (m := m k)
        W hrange (hslope k) hRk rfl rfl hpp₀ (hcountk s₂ hr₂)
      rw [if_pos hk]
      change _ ≤ _ + e k
      dsimp only [e]
      linarith only [hmain, hbad]
    · rw [if_neg hk]
      have hsame := Tier1.chance_le_one (μ k) {tx | (rankMap tx.1).SameCycle v₁ v₂}
      have hclosed := Tier1.chance_le_one (μ k) {tx | ClosedComponent
        (cutGraph arr (s₂ + R k) (deadlinesFrom (deadlineObservation tx)) (rankMap tx.1)) v₁}
      linarith

theorem lem_twopaths_of :
    Statements.lem_deadlines → Statements.lem_supply → Statements.lem_twopaths :=
  wrapper_of_core two_paths_core deadline_fibres_of

end LuceCycles.TwoPaths
