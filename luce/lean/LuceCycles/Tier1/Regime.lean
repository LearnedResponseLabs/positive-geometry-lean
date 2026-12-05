-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier1.PDFacts
import LuceCycles.Statements.Section11
import LuceCycles.Statements.Section02

open Filter MeasureTheory
open scoped ENNReal Topology

namespace LuceCycles.Tier1

private theorem weakLimit_eventuallyEq {laws laws' : ℕ → Measure (ℕ → ℝ)}
    (h : laws =ᶠ[atTop] laws') (hw : WeakLimit laws poissonDirichlet) :
    WeakLimit laws' poissonDirichlet := by
  intro f
  exact (hw f).congr' (h.mono fun _ hk => by rw [hk])

private theorem weakLimit_subsequence {laws : ℕ → Measure (ℕ → ℝ)} {ϕ : ℕ → ℕ}
    (h : StrictMono ϕ) (hw : WeakLimit laws poissonDirichlet) :
    WeakLimit (laws ∘ ϕ) poissonDirichlet :=
  fun f => (hw f).comp h.tendsto_atTop

private theorem tendsto_natSize {ϕ : ℕ → ℕ} (hϕ : StrictMono ϕ) :
    Tendsto (fun k => ((ϕ k + 1 : ℕ) : ℝ)) atTop atTop := by
  have h : StrictMono (fun k => ϕ k + 1) := fun _ _ h => Nat.succ_lt_succ (hϕ h)
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp h.tendsto_atTop

private theorem clamped_scale (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (n : ℝ) * (min x 1) ^ 2 = min ((n : ℝ) * x ^ 2) n := by
  by_cases h : x ≤ 1
  · rw [min_eq_left h, min_eq_left]
    have hs := pow_le_pow_left₀ hx h 2
    simpa using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)
  · have hx' := le_of_not_ge h
    rw [min_eq_right hx', one_pow, mul_one, min_eq_right]
    have hs := pow_le_pow_left₀ zero_le_one hx' 2
    simpa using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)

private theorem clamp_eventually_eq {d : ℕ → ℝ} {ϕ : ℕ → ℕ} (hϕ : StrictMono ϕ) {M : ℝ}
    (hbound : ∀ᶠ k in atTop, positiveSizes (scaleAt d) (ϕ k) ≤ M) :
    ∀ᶠ k in atTop, min (d (ϕ k + 1)) 1 = d (ϕ k + 1) := by
  filter_upwards [hbound, (tendsto_natSize hϕ).eventually_gt_atTop M] with k hk hk'
  apply min_eq_left
  by_contra! hd
  have hsq := pow_le_pow_left₀ zero_le_one hd.le 2
  have hl := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (ϕ k + 1))
  change ((ϕ k + 1 : ℕ) : ℝ) * d (ϕ k + 1) ^ 2 ≤ M at hk
  norm_num at hl hk hk'
  linarith

private noncomputable def extendSlopes (d : ℕ → ℝ) (ϕ : ℕ → ℕ) (base : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if n - 1 ∈ Set.range ϕ then min (d n) 1 else base n

private theorem extendSlopes_selected (d : ℕ → ℝ) (ϕ : ℕ → ℕ) (base : ℕ → ℝ) (k : ℕ) :
    extendSlopes d ϕ base (ϕ k + 1) = min (d (ϕ k + 1)) 1 := by
  classical
  simp [extendSlopes]

private theorem extendSlopes_range {d : ℕ → ℝ} (hd : ∀ n : ℕ, 0 < n → 0 < d n)
    (ϕ : ℕ → ℕ) {base : ℕ → ℝ} (hb : slopeSequence base) :
    slopeSequence (extendSlopes d ϕ base) := by
  intro n hn
  unfold extendSlopes
  split
  · exact ⟨lt_min (hd n hn) zero_lt_one, min_le_right _ _⟩
  · exact hb n hn

private theorem tendsto_of_interleaving {α : Type*} {l : Filter α} {f a b : ℕ → α} {ϕ : ℕ → ℕ}
    (hϕ : StrictMono ϕ) (ha : Tendsto a atTop l) (hb : Tendsto b atTop l)
    (hon : ∀ k, f (ϕ k) = a k) (hoff : ∀ k ∉ Set.range ϕ, f k = b k) :
    Tendsto f atTop l := by
  rw [tendsto_def]
  intro s hs
  obtain ⟨Na, hNa⟩ := eventually_atTop.1 (ha.eventually hs)
  obtain ⟨Nb, hNb⟩ := eventually_atTop.1 (hb.eventually hs)
  refine eventually_atTop.2 ⟨max (ϕ Na) Nb, fun k hk => ?_⟩
  by_cases hr : k ∈ Set.range ϕ
  · obtain ⟨j, rfl⟩ := hr
    rw [hon]
    exact hNa j (hϕ.le_iff_le.mp ((le_max_left _ _).trans hk))
  · rw [hoff k hr]
    exact hNb k ((le_max_right _ _).trans hk)

private theorem extendSlopes_limit {d : ℕ → ℝ} (hd : ∀ n : ℕ, 0 < n → 0 < d n)
    {ϕ : ℕ → ℕ} (hϕ : StrictMono ϕ) {base : ℕ → ℝ} {l : Filter ℝ}
    (ha : Tendsto (fun k => min (positiveSizes (scaleAt d) (ϕ k)) ((ϕ k + 1 : ℕ) : ℝ)) atTop l)
    (hb : Tendsto (positiveSizes (scaleAt base)) atTop l) :
    Tendsto (positiveSizes (scaleAt (extendSlopes d ϕ base))) atTop l := by
  apply tendsto_of_interleaving hϕ ha hb
  · intro k
    simp only [positiveSizes, scaleAt, extendSlopes_selected]
    exact clamped_scale _ _ (hd _ (Nat.succ_pos _)).le
  · intro k hk
    simp [positiveSizes, scaleAt, extendSlopes, hk]

private theorem finiteScale_background {κ : ℝ} (hκ : 0 < κ) :
    let base := fun n : ℕ => min (κ / Real.sqrt (n : ℝ)) 1
    slopeSequence base ∧ Tendsto (positiveSizes (scaleAt base)) atTop (𝓝 (κ ^ 2)) := by
  let base := fun n : ℕ => min (κ / Real.sqrt (n : ℝ)) 1
  have hnR {n : ℕ} (hn : 0 < n) : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · exact fun n hn => ⟨lt_min (div_pos hκ (Real.sqrt_pos.2 (hnR hn))) zero_lt_one, min_le_right _ _⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natSize (ϕ := id) strictMono_id).eventually_ge_atTop (κ ^ 2)] with k hk
    change κ ^ 2 = ((k + 1 : ℕ) : ℝ) * (min (κ / Real.sqrt ((k + 1 : ℕ) : ℝ)) 1) ^ 2
    rw [clamped_scale _ _ (by positivity), div_pow, Real.sq_sqrt (by positivity)]
    have hne := (hnR (Nat.succ_pos k)).ne'
    rw [show ((k + 1 : ℕ) : ℝ) * (κ ^ 2 / ((k + 1 : ℕ) : ℝ)) = κ ^ 2 by field_simp]
    exact (min_eq_left hk).symm

private theorem zeroScale_weakLimit (hpd : Statements.thm_pd) {d : ℕ → ℝ}
    (hd : ∀ n : ℕ, 0 < n → 0 < d n)
    (hzero : Tendsto (positiveSizes (scaleAt d)) atTop (𝓝 0))
    (arr : Arrangement) : WeakLimit (rankedCycleLaws arr d) poissonDirichlet := by
  let clamped : ℕ → ℝ := fun n => min (d n) 1
  have hs : slopeSequence clamped :=
    fun n hn => ⟨lt_min (hd n hn) zero_lt_one, min_le_right _ _⟩
  have hEq : ∀ᶠ k in atTop, min (d (k + 1)) 1 = d (k + 1) :=
    clamp_eventually_eq (ϕ := id) strictMono_id
      ((hzero.eventually_lt_const zero_lt_one).mono fun _ => le_of_lt)
  have hz : Tendsto (positiveSizes (scaleAt clamped)) atTop (𝓝 0) := by
    apply hzero.congr'
    exact hEq.mono fun k hk => by simp [positiveSizes, scaleAt, clamped, hk]
  apply weakLimit_eventuallyEq _ (hpd clamped arr hs hz).1
  exact hEq.mono fun k hk => by simp [rankedCycleLaws, clamped, hk]

private theorem positiveScale_no_pd (hwindow : Statements.thm_window) {d : ℕ → ℝ}
    (hd : ∀ n : ℕ, 0 < n → 0 < d n) (arr : Arrangement) {ϕ : ℕ → ℕ} (hϕ : StrictMono ϕ)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hlim : Tendsto (positiveSizes (scaleAt d) ∘ ϕ) atTop (𝓝 ℓ)) :
    ¬ WeakLimit (rankedCycleLaws arr d ∘ ϕ) poissonDirichlet := by
  intro hw
  let κ := Real.sqrt ℓ
  have hκ : 0 < κ := Real.sqrt_pos.2 hℓ
  let base : ℕ → ℝ := fun n => min (κ / Real.sqrt (n : ℝ)) 1
  let ext := extendSlopes d ϕ base
  have hb := finiteScale_background hκ
  have hs : slopeSequence ext := extendSlopes_range hd ϕ hb.1
  have hκsq : κ ^ 2 = ℓ := Real.sq_sqrt hℓ.le
  have hbound : ∀ᶠ k in atTop, positiveSizes (scaleAt d) (ϕ k) ≤ ℓ + 1 :=
    (hlim.eventually_lt_const (lt_add_one ℓ)).mono fun _ => le_of_lt
  have hmin : Tendsto (fun k => min (positiveSizes (scaleAt d) (ϕ k)) ((ϕ k + 1 : ℕ) : ℝ))
      atTop (𝓝 (κ ^ 2)) := by
    rw [hκsq]
    apply hlim.congr'
    filter_upwards [hbound, (tendsto_natSize hϕ).eventually_ge_atTop (ℓ + 1)] with k hk hk'
    exact (min_eq_left (hk.trans hk')).symm
  have hExt := extendSlopes_limit hd hϕ hmin hb.2
  obtain ⟨Δ, _, hwnd⟩ := hwindow κ hκ
  apply (hwnd ext arr hs hExt).2 ϕ hϕ
  apply weakLimit_eventuallyEq _ hw
  have hc := clamp_eventually_eq hϕ hbound
  exact hc.mono fun k hk => by simp [rankedCycleLaws, ext, extendSlopes_selected, hk]

private theorem firstSquare_mean_le_half_tail (arr : Arrangement) (d : ℕ → ℝ) (k : ℕ) :
    (∫ x, firstSquare x ∂rankedCycleLaws arr d k) ≤
      1 / 4 + chance (permLaw (k + 1) arr (d (k + 1)))
        {σ | (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) < (largestCycle σ : ℝ)} := by
  let μ := permLaw (k + 1) arr (d (k + 1))
  let E : Set (Equiv.Perm (Fin (k + 1))) :=
    {σ | (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) < (largestCycle σ : ℝ)}
  let x (σ : Equiv.Perm (Fin (k + 1))) := (largestCycle σ : ℝ) / ((k + 1 : ℕ) : ℝ)
  rw [ranked_firstSquare_integral]
  calc
    (∫ σ, x σ ^ 2 ∂μ) ≤ ∫ σ, (1 / 4 : ℝ) + E.indicator (fun _ => 1) σ ∂μ := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro σ
      change x σ ^ 2 ≤ 1 / 4 + E.indicator (fun _ => 1) σ
      have h := normalized_largest_mem σ
      by_cases he : σ ∈ E
      · rw [Set.indicator_of_mem he]
        exact (pow_le_pow_left₀ h.1 h.2 2).trans (by norm_num)
      · rw [Set.indicator_of_notMem he, add_zero]
        have hx : x σ ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (not_lt.mp he)
        exact (pow_le_pow_left₀ h.1 hx 2).trans_eq (by norm_num)
    _ = _ := by
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_event MeasurableSet.of_discrete]
      simp [E, μ]

private theorem infiniteScale_no_pd (hmicro : Statements.thm_micro)
    (hfrozen : Statements.prop_frozen) {d : ℕ → ℝ}
    (hd : ∀ n : ℕ, 0 < n → 0 < d n) (arr : Arrangement) {ϕ : ℕ → ℕ} (hϕ : StrictMono ϕ)
    (hlim : Tendsto (positiveSizes (scaleAt d) ∘ ϕ) atTop atTop) :
    ¬ WeakLimit (rankedCycleLaws arr d ∘ ϕ) poissonDirichlet := by
  intro hw
  let base : ℕ → ℝ := fun _ => 1
  let ext := extendSlopes d ϕ base
  have hs : slopeSequence ext := extendSlopes_range hd ϕ (fun _ _ => ⟨zero_lt_one, le_rfl⟩)
  have hmin : Tendsto (fun k => min (positiveSizes (scaleAt d) (ϕ k)) ((ϕ k + 1 : ℕ) : ℝ))
      atTop atTop := by
    apply tendsto_atTop.2
    intro R
    filter_upwards [hlim.eventually_ge_atTop R, (tendsto_natSize hϕ).eventually_ge_atTop R] with k h₁ h₂
    exact le_min h₁ h₂
  have hb : Tendsto (positiveSizes (scaleAt base)) atTop atTop := by
    have hEq : positiveSizes (scaleAt base) = fun k : ℕ => ((k + 1 : ℕ) : ℝ) := by
      funext k
      simp [positiveSizes, scaleAt, base]
    rw [hEq]
    exact tendsto_natSize (ϕ := id) strictMono_id
  have hExt := extendSlopes_limit hd hϕ hmin hb
  let E (k : ℕ) : Set (Equiv.Perm (Fin (k + 1))) :=
    {σ | (1 / 2 : ℝ) * ((k : ℝ) + 1) < (largestCycle σ : ℝ)}
  let small (k : ℕ) := chance (pathLaws arr ext k) (E k)
  let frozen (k : ℕ) := ⨆ t : Set.Ici (1 : ℝ), chance (permLaw (k + 1) arr t) (E k)
  have hsmall : Tendsto small atTop (𝓝 0) := by
    have hm := hmicro.2 ext arr hs hExt (1 / 2) (by norm_num)
    apply hm.congr
    intro k
    congr 1
    ext σ
    have hn : 0 < (k : ℝ) + 1 := by positivity
    have hn' : 0 ≤ (k : ℝ) + 1 := hn.le
    simp only [E, Set.mem_setOf_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg (largestCycle σ)) hn'), lt_div_iff₀ hn]
  have hfreeze : Tendsto frozen atTop (𝓝 0) := hfrozen.2.2.2.2.1 arr (1 / 2) (by norm_num)
  have hFnon (k : ℕ) : 0 ≤ frozen k := by
    have hbdd : BddAbove (Set.range (fun t : Set.Ici (1 : ℝ) => chance (permLaw (k + 1) arr t) (E k))) := by
      exact ⟨1, by rintro _ ⟨t, rfl⟩; exact chance_le_one _ _⟩
    exact (chance_nonneg (permLaw (k + 1) arr 1) (E k)).trans
      (le_ciSup hbdd (⟨1, Set.mem_Ici.mpr le_rfl⟩ : Set.Ici (1 : ℝ)))
  have hbound (k : ℕ) : chance (pathLaws arr d (ϕ k)) (E (ϕ k)) ≤
      small (ϕ k) + frozen (ϕ k) := by
    by_cases h : d (ϕ k + 1) ≤ 1
    · have heq : pathLaws arr d (ϕ k) = pathLaws arr ext (ϕ k) := by
        simp [pathLaws, ext, extendSlopes_selected, min_eq_left h]
      rw [heq]
      exact le_add_of_nonneg_right (hFnon _)
    · have h' := le_of_not_ge h
      have hbdd : BddAbove (Set.range (fun t : Set.Ici (1 : ℝ) =>
          chance (permLaw (ϕ k + 1) arr t) (E (ϕ k)))) :=
        ⟨1, by rintro _ ⟨t, rfl⟩; exact chance_le_one _ _⟩
      have hle := le_ciSup hbdd (⟨d (ϕ k + 1), h'⟩ : Set.Ici (1 : ℝ))
      exact hle.trans (le_add_of_nonneg_left (chance_nonneg _ _))
  have hTails := ((hsmall.add hfreeze).comp hϕ.tendsto_atTop).const_add (1 / 4)
  have hle : (∫ x, firstSquare x ∂poissonDirichlet) ≤ 1 / 4 := by
    have hconv : Tendsto (fun k => 1 / 4 + (small (ϕ k) + frozen (ϕ k))) atTop (𝓝 (1 / 4)) := by
      simpa only [add_zero, Function.comp_apply] using hTails
    apply le_of_tendsto_of_tendsto' (hw firstSquare) hconv
    intro k
    have hi := firstSquare_mean_le_half_tail arr d (ϕ k)
    simp only [Nat.cast_add, Nat.cast_one] at hi
    exact hi.trans (add_le_add_right (hbound k) _)
  linarith [pd_firstSquare_mean]

private theorem nonzeroScale_has_subsequence {d : ℕ → ℝ}
    (h : ¬ Tendsto (positiveSizes (scaleAt d)) atTop (𝓝 0)) :
    ∃ ϕ : ℕ → ℕ, StrictMono ϕ ∧
      ((∃ ℓ : ℝ, 0 < ℓ ∧ Tendsto (positiveSizes (scaleAt d) ∘ ϕ) atTop (𝓝 ℓ)) ∨
        Tendsto (positiveSizes (scaleAt d) ∘ ϕ) atTop atTop) := by
  let z := positiveSizes (scaleAt d)
  have hz (k : ℕ) : 0 ≤ z k := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, hlarge⟩ := h
  have hfreq : ∃ᶠ k in atTop, ε ≤ z k := by
    rw [frequently_atTop]
    intro N
    obtain ⟨k, hk, hεk⟩ := hlarge N
    refine ⟨k, hk, ?_⟩
    change ε ≤ dist (z k) 0 at hεk
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hz k)] using hεk
  obtain ⟨ψ, hψ, hψpos⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨ℓ, θ, hθ, hℓ⟩ := CompactSpace.tendsto_subseq
    (fun k => ENNReal.ofReal (z (ψ k)))
  let ϕ := ψ ∘ θ
  refine ⟨ϕ, hψ.comp hθ, ?_⟩
  by_cases htop : ℓ = ∞
  · right
    apply ENNReal.tendsto_ofReal_nhds_top.1
    rwa [← htop]
  · left
    have hfinite := ENNReal.tendsto_toReal htop |>.comp hℓ
    have hℓR : Tendsto (z ∘ ϕ) atTop (𝓝 ℓ.toReal) := by
      apply hfinite.congr
      intro k
      exact ENNReal.toReal_ofReal (hz (ϕ k))
    have hpos := ge_of_tendsto hℓR (Eventually.of_forall (fun k => hψpos (θ k)))
    exact ⟨ℓ.toReal, hε.trans_le hpos, hℓR⟩

private theorem ratio_scale_equiv (β : ℕ → ℝ) (hβ : ∀ n : ℕ, 0 < n → 0 < β n) :
    Tendsto (positiveSizes (fun n => β n / Real.sqrt n)) atTop (𝓝 0) ↔
      Tendsto (positiveSizes (scaleAt (fun n => β n / n))) atTop (𝓝 0) := by
  let r k := β (k + 1) / Real.sqrt ((k + 1 : ℕ) : ℝ)
  let z := positiveSizes (scaleAt (fun n => β n / n))
  have hr (k : ℕ) : 0 ≤ r k := div_nonneg (hβ _ (Nat.succ_pos _)).le (Real.sqrt_nonneg _)
  have hsq (k : ℕ) : r k ^ 2 = z k := by
    dsimp [r, z, positiveSizes, scaleAt]
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
    have hn : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  change Tendsto r atTop (𝓝 0) ↔ Tendsto z atTop (𝓝 0)
  constructor
  · intro h
    have h' : Tendsto (fun k => r k ^ 2) atTop (𝓝 0) := by simpa using h.pow 2
    exact h'.congr hsq
  · intro h
    have h' : Tendsto (fun k => Real.sqrt (z k)) atTop (𝓝 0) := by simpa using h.sqrt
    exact h'.congr fun k => by rw [← hsq, Real.sqrt_sq (hr k)]

theorem pd_regime_from_results : Statements.thm_pd → Statements.thm_micro →
    Statements.thm_window → Statements.prop_frozen → Statements.cor_pd_regime := by
  intro hpd hmicro hwindow hfrozen β arr hβ
  let d : ℕ → ℝ := fun n => β n / n
  have hd (n : ℕ) (hn : 0 < n) : 0 < d n := div_pos (hβ n hn) (by exact_mod_cast hn)
  have hreg : WeakLimit (rankedCycleLaws arr d) poissonDirichlet ↔
      Tendsto (positiveSizes (scaleAt d)) atTop (𝓝 0) := by
    constructor
    · intro hw
      by_contra hn
      obtain ⟨ϕ, hϕ, ⟨ℓ, hℓ, hlim⟩ | hlim⟩ := nonzeroScale_has_subsequence hn
      · exact positiveScale_no_pd hwindow hd arr hϕ hℓ hlim (weakLimit_subsequence hϕ hw)
      · exact infiniteScale_no_pd hmicro hfrozen hd arr hϕ hlim (weakLimit_subsequence hϕ hw)
    · exact fun h => zeroScale_weakLimit hpd hd h arr
  exact ⟨hreg.trans (ratio_scale_equiv β hβ).symm, hreg⟩

end LuceCycles.Tier1
