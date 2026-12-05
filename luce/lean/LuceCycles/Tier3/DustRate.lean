-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier3.Elementary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory Equiv Equiv.Perm
open scoped Topology

namespace LuceCycles.Tier3

noncomputable def dustExponent : ℝ := 1 / (64 * (Real.exp 8 - 1))

theorem dustExponent_pos : 0 < dustExponent := by
  unfold dustExponent
  have h := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 8)
  positivity

private theorem dustExponent_le : dustExponent ≤ 1 / 16 := by
  have h := Real.add_one_le_exp 8
  unfold dustExponent
  apply (div_le_iff₀ (by linarith : 0 < 64 * (Real.exp 8 - 1))).2
  linarith

theorem shortCycleMass_nonneg {n : ℕ} (σ : Perm (Fin n)) (ε : ℝ) :
    0 ≤ shortCycleMass ε σ := by
  unfold shortCycleMass
  positivity

theorem shortCycleMass_le_one {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n)) (ε : ℝ) :
    shortCycleMass ε σ ≤ 1 := by
  unfold shortCycleMass
  apply (div_le_iff₀ (by exact_mod_cast hn)).2
  rw [one_mul]
  exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

theorem largest_le_chance_shortMean {n : ℕ} (hn : 0 < n) (arr : Arrangement) (d ε : ℝ) :
    chance (permLaw n arr d) {σ | (largestCycle σ : ℝ) ≤ ε * n} ≤
      ∫ σ, shortCycleMass ε σ ∂permLaw n arr d := by
  rw [← div_one (∫ σ, shortCycleMass ε σ ∂permLaw n arr d)]
  apply Tier1.chance_le_integral_div zero_lt_one Integrable.of_finite
    (fun σ => shortCycleMass_nonneg σ ε)
  intro σ h
  have hAll : (Finset.univ.filter (fun s : Fin n => (cycleLength σ s : ℝ) ≤ ε * n)) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro s _
    exact (show (cycleLength σ s : ℝ) ≤ largestCycle σ by
      exact_mod_cast Tier1.cycleLength_le_largest σ s).trans h
  simp only [shortCycleMass, hAll, Finset.card_univ, Fintype.card_fin]
  rw [div_self (by exact_mod_cast hn.ne')]

private theorem shortMass_zero {n : ℕ} (σ : Perm (Fin n)) (ε : ℝ)
    (h : ε * n < 1) : shortCycleMass ε σ = 0 := by
  have hEmpty : (Finset.univ.filter fun s : Fin n => (cycleLength σ s : ℝ) ≤ ε * n) = ∅ := by
    apply Finset.filter_false_of_mem
    intro s _
    exact not_le.mpr (h.trans_le (by exact_mod_cast cycleLength_pos σ s))
  simp [shortCycleMass, hEmpty]

private theorem window_width_envelope (d : ℕ → ℝ) (κ : ℝ) (hwin : InCriticalWindow d κ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ k : ℕ in atTop,
      let N := ((k + 1 : ℕ) : ℝ)
      let w := width (d (k + 1))
      N ^ (1 / 2 : ℝ) / M ≤ w ∧ w ≤ M * N ^ (1 / 2 : ℝ) ∧ N * d (k + 1) ^ 2 ≤ 2 * κ ^ 2 := by
  obtain ⟨hκ, hd, hLimit⟩ := hwin
  let M := 1 + 2 * κ ^ 2 + 2 / κ ^ 2
  have hκ₂ := sq_pos_of_pos hκ
  have hM : 1 ≤ M := by dsimp [M]; linarith [sq_nonneg κ, (show 0 ≤ 2 / κ ^ 2 by positivity)]
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hMSq : M ≤ M ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right hM₀.le hM
  have hM₂ : 2 * κ ^ 2 ≤ M ^ 2 :=
    (show 2 * κ ^ 2 ≤ M by dsimp [M]; linarith [(show 0 ≤ 2 / κ ^ 2 by positivity)]).trans hMSq
  have hM₃ : 2 / κ ^ 2 ≤ M ^ 2 :=
    (show 2 / κ ^ 2 ≤ M by dsimp [M]; nlinarith [sq_nonneg κ]).trans hMSq
  refine ⟨M, hM, ?_⟩
  have hlo : Set.Ioo (κ ^ 2 / 2) (2 * κ ^ 2) ∈ 𝓝 (κ ^ 2) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hLimit.eventually hlo] with k hk
  let N := ((k + 1 : ℕ) : ℝ)
  let s := N ^ (1 / 2 : ℝ)
  let w := width (d (k + 1))
  let z := N * d (k + 1) ^ 2
  have hN : 0 < N := by dsimp [N]; positivity
  have hw : 0 < w := inv_pos.mpr (hd _ (Nat.succ_pos _)).1
  have hs : 0 < s := by dsimp [s]; positivity
  have hS : s ^ 2 = N := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have hz₁ : κ ^ 2 / 2 < z := hk.1
  have hz₂ : z < 2 * κ ^ 2 := hk.2
  have hzW : z * w ^ 2 = N := by
    dsimp [z, w, width]
    field_simp [(hd _ (Nat.succ_pos _)).1.ne']
  have h₁ : N ≤ M ^ 2 * w ^ 2 := by
    rw [← hzW]
    exact mul_le_mul_of_nonneg_right (hz₂.le.trans hM₂) (sq_nonneg _)
  have h₂ : w ^ 2 ≤ M ^ 2 * N := by
    have hz₃ : (2 / κ ^ 2) * z ≥ 1 := by
      calc
        (1 : ℝ) = (2 / κ ^ 2) * (κ ^ 2 / 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hz₁.le (by positivity)
    calc
      _ ≤ ((2 / κ ^ 2) * z) * w ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hz₃
      _ = (2 / κ ^ 2) * N := by rw [mul_assoc, hzW]
      _ ≤ _ := mul_le_mul_of_nonneg_right hM₃ hN.le
  change s / M ≤ w ∧ w ≤ M * s ∧ z ≤ 2 * κ ^ 2
  refine ⟨(div_le_iff₀ hM₀).2 ?_, ?_, hz₂.le⟩
  · have h : s ^ 2 ≤ (w * M) ^ 2 := by rw [hS]; nlinarith only [h₁]
    exact le_of_sq_le_sq h (by positivity)
  · have h : w ^ 2 ≤ (M * s) ^ 2 := by rw [mul_pow, hS]; exact h₂
    exact le_of_sq_le_sq h (by positivity)

private theorem mul_rpow_bounds {N x y C B p q : ℝ} (hN : 0 < N) (hC : 0 ≤ C)
    (hy : 0 ≤ y) (hx : x ≤ C * N ^ p) (hy' : y ≤ B * N ^ q) :
    x * y ≤ (C * B) * N ^ (p + q) := by
  have h := mul_le_mul hx hy' hy (mul_nonneg hC (by positivity : 0 ≤ N ^ p))
  rw [Real.rpow_add hN]
  calc
    _ ≤ (C * N ^ p) * (B * N ^ q) := h
    _ = _ := by ring

private theorem pow_width_bound {N M w t : ℝ} (hN : 0 < N) (hM : 0 < M)
    (hw : N ^ (1 / 2 : ℝ) / M ≤ w) (ht : t ≤ 0) :
    w ^ t ≤ M ^ (-t) * N ^ (t / 2) := by
  calc
    _ ≤ (N ^ (1 / 2 : ℝ) / M) ^ t :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hw ht
    _ = _ := by
      rw [Real.div_rpow (by positivity) hM.le, ← Real.rpow_mul hN.le,
        Real.rpow_neg hM.le, div_eq_mul_inv]
      ring_nf

private theorem log_le_dust_power {N : ℝ} (hN : 0 < N) :
    Real.log N ≤ 32 * N ^ (1 / 32 : ℝ) := by
  have h : Real.log N / 32 ≤ Real.exp (Real.log N / 32) := by
    linarith [Real.add_one_le_exp (Real.log N / 32)]
  rw [Real.rpow_def_of_pos hN, show Real.log N * (1 / 32) = Real.log N / 32 by ring]
  linarith

private theorem exp_dust_power {w c : ℝ} (hw : 0 < w) (hc : 0 < c) :
    Real.exp (-c * w ^ (1 / 4 : ℝ)) ≤ ((8 : ℕ).factorial : ℝ) / c ^ 8 * w ^ (-2 : ℝ) := by
  let v := c * w ^ (1 / 4 : ℝ)
  have hv : 0 < v := by dsimp [v]; positivity
  have h := Real.pow_div_factorial_le_exp v hv.le 8
  have he : Real.exp (-c * w ^ (1 / 4 : ℝ)) = (Real.exp v)⁻¹ := by
    rw [show -c * w ^ (1 / 4 : ℝ) = -v by dsimp [v]; ring, Real.exp_neg]
  rw [he]
  refine (inv_anti₀ (by positivity) h).trans_eq ?_
  dsimp [v]
  rw [mul_pow, ← Real.rpow_natCast (w ^ (1 / 4 : ℝ)), ← Real.rpow_mul hw.le,
    show (1 / 4 : ℝ) * ↑(8 : ℕ) = 2 by norm_num, Real.rpow_neg hw.le,
    show (2 : ℝ) = ↑(2 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp

private theorem sum_dust_errors {N M w D z H₀ c ε : ℝ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hw : 1 ≤ w)
    (hLower : N ^ (1 / 2 : ℝ) / M ≤ w) (hUpper : w ≤ M * N ^ (1 / 2 : ℝ))
    (hSpan : D ≤ M * N ^ (1 / 2 : ℝ)) {Z : ℝ} (hZ : 0 ≤ Z) (hz : 0 ≤ z) (hz' : z ≤ Z)
    (hH : 0 < H₀) (hc : 0 < c) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hεN : N⁻¹ ≤ ε) :
    let Q : ℕ := 2 * ⌈ε ^ (-1 / 8 : ℝ)⌉₊
    let H := H₀ + Real.log (1 / ε) / 32
    let B := 4 * (M * (Real.log M + 16) + 1) + M ^ (8 : ℝ) + Real.exp (-dustExceptionRate * H₀) +
      Real.exp H₀ * (Z / 2) + Real.exp H₀ * (Real.log M + 16) * M ^ (1 / 4 : ℝ) + 4 +
      (H₀ + 1) * M ^ (1 / 2 : ℝ) + (M + 1) * ((8 : ℕ).factorial : ℝ) / c ^ 8 * M ^ (2 : ℝ)
    Q * (w * Real.log w + 1) / N + w ^ (-8 : ℤ) + Real.exp (-dustExceptionRate * H) +
      Real.exp H * (z / Q + Real.log w / w ^ (1 / 4 : ℝ)) + Q * ε +
      H * w ^ (-1 / 2 : ℝ) + (D + 1) * Real.exp (-c * w ^ (1 / 4 : ℝ)) ≤
        B * ε ^ dustExponent := by
  let Q : ℕ := 2 * ⌈ε ^ (-1 / 8 : ℝ)⌉₊
  let H := H₀ + Real.log (1 / ε) / 32
  let q := (Q : ℝ)
  let A := Real.log M + 16
  have hN₀ := zero_lt_one.trans_le hN
  have hM₀ := zero_lt_one.trans_le hM
  have hw₀ := zero_lt_one.trans_le hw
  have hA : 0 ≤ A := by dsimp [A]; linarith [Real.log_nonneg hM]
  have hlogN := log_le_dust_power hN₀
  have hεinv : 1 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by simpa using hε₁)
  have hinv : 1 / ε ≤ N := by
    rw [one_div]
    simpa using inv_anti₀ (inv_pos.mpr hN₀) hεN
  have hεlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg hεinv
  have hlogB : Real.log (1 / ε) ≤ Real.log N :=
    Real.log_le_log (by positivity) hinv
  have hlogw : Real.log w ≤ A * N ^ (1 / 32 : ℝ) := by
    have hlog := Real.log_le_log hw₀ hUpper
    rw [Real.log_mul hM₀.ne' (by positivity), Real.log_rpow hN₀] at hlog
    have hPow : 1 ≤ N ^ (1 / 32 : ℝ) := Real.one_le_rpow hN (by norm_num)
    dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_left hPow (Real.log_nonneg hM)]
  have hEps (t : ℝ) (ht : dustExponent ≤ t) : ε ^ t ≤ ε ^ dustExponent :=
    Real.rpow_le_rpow_of_exponent_ge hε hε₁ ht
  have hNpow (t : ℝ) (ht : t ≤ -1 / 16) : N ^ t ≤ ε ^ dustExponent := by
    calc
      _ ≤ N ^ (-dustExponent) := Real.rpow_le_rpow_of_exponent_le hN (by linarith [dustExponent_le])
      _ = (N⁻¹) ^ dustExponent := by rw [Real.inv_rpow hN₀.le, Real.rpow_neg hN₀.le]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hεN dustExponent_pos.le
  have hqlo : 2 * ε ^ (-1 / 8 : ℝ) ≤ q := by
    dsimp [q, Q]
    push_cast
    linarith [Nat.le_ceil (ε ^ (-1 / 8 : ℝ))]
  have hqhi : q ≤ 4 * ε ^ (-1 / 8 : ℝ) := by
    have h1 : 1 ≤ ε ^ (-1 / 8 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num : (-1 / 8 : ℝ) ≤ 0)
    dsimp [q, Q]
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ ε ^ (-1 / 8 : ℝ) by positivity)]
  have hqN : q ≤ 4 * N ^ (1 / 8 : ℝ) := by
    have he : ε ^ (-1 / 8 : ℝ) = (1 / ε) ^ (1 / 8 : ℝ) := by
      rw [one_div, Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
      congr 1
      norm_num
    exact hqhi.trans (mul_le_mul_of_nonneg_left
      (he ▸ Real.rpow_le_rpow (by positivity) hinv (by norm_num : (0 : ℝ) ≤ 1 / 8)) (by norm_num))
  have hqpos : 0 < q := (by positivity : 0 < 2 * ε ^ (-1 / 8 : ℝ)).trans_le hqlo
  have hHlo : H₀ ≤ H := by dsimp [H]; linarith
  have hHhi : H ≤ (H₀ + 1) * N ^ (1 / 32 : ℝ) := by
    have hP : 1 ≤ N ^ (1 / 32 : ℝ) := Real.one_le_rpow hN (by norm_num)
    dsimp [H]
    nlinarith [mul_le_mul_of_nonneg_left hP hH.le]
  have hexpH : Real.exp H = Real.exp H₀ * ε ^ (-1 / 32 : ℝ) := by
    dsimp [H]
    rw [Real.exp_add, Real.log_div one_ne_zero hε.ne', Real.log_one, zero_sub,
      Real.rpow_def_of_pos hε]
    congr 2
    ring
  have hexpHN : Real.exp H ≤ Real.exp H₀ * N ^ (1 / 32 : ℝ) := by
    rw [hexpH, show (-1 / 32 : ℝ) = -(1 / 32) by ring, Real.rpow_neg hε.le, ← Real.inv_rpow hε.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by simpa [one_div] using hinv)
      (by norm_num : (0 : ℝ) ≤ 1 / 32)) (by positivity)
  have hdenom {t : ℝ} (ht : 0 ≤ t) :
      1 / w ^ t ≤ M ^ t * N ^ (-(t / 2)) := by
    rw [one_div, ← Real.rpow_neg hw₀.le]
    simpa only [neg_neg, neg_div] using pow_width_bound hN₀ hM₀ hLower (neg_nonpos.mpr ht)
  have h₁ : q * (w * Real.log w + 1) / N ≤ 4 * (M * A + 1) * ε ^ dustExponent := by
    have h := mul_rpow_bounds hN₀ hM₀.le (Real.log_nonneg hw) hUpper hlogw
    have h₀ : 1 ≤ N ^ ((1 / 2 : ℝ) + 1 / 32) := Real.one_le_rpow hN (by norm_num)
    have h' : w * Real.log w + 1 ≤ (M * A + 1) * N ^ ((1 / 2 : ℝ) + 1 / 32) := by
      rw [add_mul, one_mul]
      exact add_le_add h h₀
    have hh := mul_rpow_bounds hN₀ (by norm_num : (0 : ℝ) ≤ 4)
      (by linarith [mul_nonneg hw₀.le (Real.log_nonneg hw)] : 0 ≤ w * Real.log w + 1) hqN h'
    calc
      _ ≤ (4 * (M * A + 1) * N ^ ((1 / 8 : ℝ) + (1 / 2 + 1 / 32))) / N :=
        div_le_div_of_nonneg_right hh hN₀.le
      _ = 4 * (M * A + 1) * N ^ (-11 / 32 : ℝ) := by
        rw [mul_div_assoc]
        have he : N ^ ((1 / 8 : ℝ) + (1 / 2 + 1 / 32)) / N = N ^ (-11 / 32 : ℝ) := by
          calc
            _ = N ^ ((1 / 8 : ℝ) + (1 / 2 + 1 / 32)) / N ^ (1 : ℝ) := by simp
            _ = _ := by rw [← Real.rpow_sub hN₀]; congr 1; norm_num
        rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hNpow _ (by norm_num)) (by positivity)
  have h₂ : w ^ (-8 : ℤ) ≤ M ^ (8 : ℝ) * ε ^ dustExponent := by
    rw [← Real.rpow_intCast]
    have h := pow_width_bound hN₀ hM₀ hLower (by norm_num : (-8 : ℝ) ≤ 0)
    norm_num at h ⊢
    have he := hNpow (-4) (by norm_num)
    norm_num at he
    exact h.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h₃ : Real.exp (-dustExceptionRate * H) ≤ Real.exp (-dustExceptionRate * H₀) * ε ^ dustExponent := by
    have hExp : dustExceptionRate / 32 = 2 * dustExponent := by
      unfold dustExceptionRate dustExponent
      have h := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 8)
      field_simp [ne_of_gt (sub_pos.mpr h)]
      norm_num
    have h : Real.exp (-dustExceptionRate * H) =
        Real.exp (-dustExceptionRate * H₀) * ε ^ (2 * dustExponent) := by
      dsimp [H]
      rw [mul_add, Real.exp_add, Real.rpow_def_of_pos hε,
        Real.log_div one_ne_zero hε.ne', Real.log_one, zero_sub, ← hExp]
      congr 2
      ring
    rw [h]
    exact mul_le_mul_of_nonneg_left (hEps _ (by linarith [dustExponent_pos])) (by positivity)
  have h₄ : Real.exp H * (z / q) ≤ Real.exp H₀ * (Z / 2) * ε ^ dustExponent := by
    have hb : 0 < 2 * ε ^ (-1 / 8 : ℝ) := by positivity
    have h : z / q ≤ (Z / 2) * ε ^ (1 / 8 : ℝ) := by
      calc
        _ ≤ Z / (2 * ε ^ (-1 / 8 : ℝ)) := div_le_div₀ (by positivity : 0 ≤ Z) hz' hb hqlo
        _ = _ := by rw [show (-1 / 8 : ℝ) = -(1 / 8) by ring, Real.rpow_neg hε.le]; field_simp
    rw [hexpH]
    have hh := mul_rpow_bounds hε (Real.exp_pos _).le (div_nonneg hz hqpos.le)
      (le_rfl : Real.exp H₀ * ε ^ (-1 / 32 : ℝ) ≤ _) h
    exact hh.trans (mul_le_mul_of_nonneg_left (hEps _ (by linarith [dustExponent_le])) (by positivity))
  have h₅ : Real.exp H * (Real.log w / w ^ (1 / 4 : ℝ)) ≤
      Real.exp H₀ * A * M ^ (1 / 4 : ℝ) * ε ^ dustExponent := by
    have hx := mul_rpow_bounds hN₀ hA (by positivity : 0 ≤ 1 / w ^ (1 / 4 : ℝ))
      hlogw (hdenom (t := 1 / 4) (by norm_num))
    rw [mul_one_div] at hx
    have hy := mul_rpow_bounds hN₀ (Real.exp_pos _).le
      (div_nonneg (Real.log_nonneg hw) (by positivity)) hexpHN hx
    rw [← mul_assoc] at hy
    exact hy.trans (mul_le_mul_of_nonneg_left (hNpow _ (by norm_num)) (by positivity))
  have h₆ : q * ε ≤ 4 * ε ^ dustExponent := by
    have h := mul_rpow_bounds hε (by norm_num : (0 : ℝ) ≤ 4) hε.le hqhi
      (show ε ≤ 1 * ε ^ (1 : ℝ) by simp)
    rw [mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hEps _ (by linarith [dustExponent_le])) (by norm_num))
  have h₇ : H * w ^ (-1 / 2 : ℝ) ≤ (H₀ + 1) * M ^ (1 / 2 : ℝ) * ε ^ dustExponent := by
    have hp := pow_width_bound hN₀ hM₀ hLower (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    have hh := mul_rpow_bounds hN₀ (by positivity : 0 ≤ H₀ + 1)
      (by positivity : 0 ≤ w ^ (-1 / 2 : ℝ)) hHhi hp
    refine hh.trans ?_
    rw [show -(-1 / 2 : ℝ) = 1 / 2 by ring]
    exact mul_le_mul_of_nonneg_left (hNpow _ (by norm_num)) (by positivity)
  have h₈ : (D + 1) * Real.exp (-c * w ^ (1 / 4 : ℝ)) ≤
      (M + 1) * ((8 : ℕ).factorial : ℝ) / c ^ 8 * M ^ (2 : ℝ) * ε ^ dustExponent := by
    have hDP : D + 1 ≤ (M + 1) * N ^ (1 / 2 : ℝ) := by
      rw [add_mul, one_mul]
      exact add_le_add hSpan (Real.one_le_rpow hN (by norm_num))
    have he : Real.exp (-c * w ^ (1 / 4 : ℝ)) ≤
        (((8 : ℕ).factorial : ℝ) / c ^ 8 * M ^ (2 : ℝ)) * N ^ (-1 : ℝ) := by
      refine (exp_dust_power hw₀ hc).trans ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hp := pow_width_bound hN₀ hM₀ hLower (by norm_num : (-2 : ℝ) ≤ 0)
      simpa only [show (-2 / 2 : ℝ) = -1 by norm_num, neg_neg] using hp
    have hh := mul_rpow_bounds hN₀ (by positivity : 0 ≤ M + 1) (Real.exp_pos _).le hDP he
    refine hh.trans ?_
    rw [← mul_assoc, mul_div_assoc, mul_assoc (M + 1)]
    have h := mul_le_mul_of_nonneg_left (hNpow _ (by norm_num : (1 / 2 : ℝ) + -1 ≤ -1 / 16))
      (by positivity : 0 ≤ (M + 1) * (((8 : ℕ).factorial : ℝ) / c ^ 8 * M ^ (2 : ℝ)))
    convert h using 1
  change q * (w * Real.log w + 1) / N + w ^ (-8 : ℤ) + Real.exp (-dustExceptionRate * H) +
    Real.exp H * (z / q + Real.log w / w ^ (1 / 4 : ℝ)) + q * ε +
    H * w ^ (-1 / 2 : ℝ) + (D + 1) * Real.exp (-c * w ^ (1 / 4 : ℝ)) ≤ _
  rw [mul_add (Real.exp H)]
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

/-- The uniform power bound for the short-cycle mass in the critical window. -/
theorem dust_mean_power (hBound : Statements.lem_nodust_bound)
    (d : ℕ → ℝ) (κ : ℝ) (hwin : InCriticalWindow d κ) (arr : Arrangement) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ (k : ℕ) (ε : ℝ), n₀ ≤ k + 1 → 0 < ε → ε ≤ 1 →
      (∫ σ, shortCycleMass ε σ ∂pathLaws arr d k) ≤ C * ε ^ dustExponent := by
  obtain ⟨H₀, w₀, C, c, hH₀, hw₀, hC, hc, hmain⟩ := hBound
  obtain ⟨M, hM, hEnv⟩ := window_width_envelope d κ hwin
  let Z := 2 * κ ^ 2
  let B := 4 * (M * (Real.log M + 16) + 1) + M ^ (8 : ℝ) + Real.exp (-dustExceptionRate * H₀) +
    Real.exp H₀ * (Z / 2) + Real.exp H₀ * (Real.log M + 16) * M ^ (1 / 4 : ℝ) + 4 +
    (H₀ + 1) * M ^ (1 / 2 : ℝ) + (M + 1) * ((8 : ℕ).factorial : ℝ) / c ^ 8 * M ^ (2 : ℝ)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hB : 0 < B := by
    have hLm := Real.log_nonneg hM
    dsimp [B]
    positivity
  let N (k : ℕ) := ((k + 1 : ℕ) : ℝ)
  have hNt : Tendsto N atTop atTop := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using
      tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have ht₁ : ∀ᶠ k in atTop, max w₀ (Real.exp 1) * M ≤ N k ^ (1 / 2 : ℝ) :=
    (tendsto_atTop.1 ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hNt)) (max w₀ (Real.exp 1) * M)
  have ht₂ : ∀ᶠ k in atTop, 160 * M ≤ N k ^ (3 / 8 : ℝ) :=
    (tendsto_atTop.1 ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hNt)) (160 * M)
  have hs : ∀ᶠ k in atTop, ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      (∫ σ, shortCycleMass ε σ ∂pathLaws arr d k) ≤ (C * B) * ε ^ dustExponent := by
    filter_upwards [hEnv, ht₁, ht₂, tendsto_atTop.1 hNt 2] with k hk hk₁ hk₂ hk₃
    intro ε hε hε₁
    let t := d (k + 1)
    let w := width t
    let D := span (k + 1) t
    have hn : 0 < k + 1 := Nat.succ_pos _
    have ht := hwin.2.1 (k + 1) hn
    have hw : 1 ≤ w := width_one_le ht
    have hn₀ : 0 < N k := zero_lt_two.trans_le hk₃
    have hM₀ : 0 < M := zero_lt_one.trans_le hM
    have hW₀ : 0 < w := zero_lt_one.trans_le hw
    have hwCut : max w₀ (Real.exp 1) ≤ w := ((le_div_iff₀ hM₀).2 hk₁).trans hk.1
    have hw₀' : w₀ ≤ w := (le_max_left _ _).trans hwCut
    have hwLog : 1 ≤ Real.log w := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hwCut)
    by_cases hsmall : ε * N k < 1
    · have hzero (σ : Perm (Fin (k + 1))) : shortCycleMass ε σ = 0 := shortMass_zero σ ε hsmall
      simp only [hzero, integral_zero]
      positivity
    · have hεN : (N k)⁻¹ ≤ ε := by
        rw [← one_div]
        exact (div_le_iff₀ hn₀).2 (le_of_not_gt hsmall)
      let Q := 2 * ⌈ε ^ (-1 / 8 : ℝ)⌉₊
      let H := H₀ + Real.log (1 / ε) / 32
      have hεinv : 1 ≤ 1 / ε := (le_div_iff₀ hε).2 (by simpa using hε₁)
      have hH : H₀ ≤ H := by
        dsimp [H]
        linarith [Real.log_nonneg hεinv]
      have hq₀ : 0 < ⌈ε ^ (-1 / 8 : ℝ)⌉₊ :=
        Nat.lt_ceil.mpr (by simpa using (show 0 < ε ^ (-1 / 8 : ℝ) by positivity))
      have hQ₂ : 2 ≤ Q := by dsimp [Q]; omega
      have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
      have hqN : (Q : ℝ) ≤ 4 * N k ^ (1 / 8 : ℝ) := by
        have he₀ : 1 / ε ≤ N k := by
          rw [one_div]
          simpa using inv_anti₀ (inv_pos.mpr hn₀) hεN
        have he : ε ^ (-1 / 8 : ℝ) = (1 / ε) ^ (1 / 8 : ℝ) := by
          rw [one_div, Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
          congr 1
          norm_num
        have hceil := Nat.ceil_lt_add_one (show 0 ≤ ε ^ (-1 / 8 : ℝ) by positivity)
        have hev : ε ^ (-1 / 8 : ℝ) ≤ N k ^ (1 / 8 : ℝ) :=
          he ▸ Real.rpow_le_rpow (by positivity) he₀ (by norm_num)
        have hN : 1 ≤ N k ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        dsimp [Q]
        push_cast
        linarith
      let s := N k ^ (1 / 2 : ℝ)
      have hs₀ : 0 < s := by dsimp [s]; positivity
      have hS : s * s = N k := by
        dsimp [s]
        rw [← Real.rpow_add hn₀]
        norm_num
      have hD : D = (N k - 1) / w := by
        dsimp only [D, span, w, width, N]
        rw [div_inv_eq_mul, mul_comm]
      have hDlo : s / (2 * M) ≤ D := by
        rw [hD]
        calc
          _ = (N k / 2) / (M * s) := by rw [← hS]; field_simp
          _ ≤ (N k / 2) / w :=
            div_le_div_of_nonneg_left (by positivity) hW₀ hk.2.1
          _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hW₀.le
      have hDhi : D ≤ M * s := by
        rw [hD]
        calc
          _ ≤ N k / (s / M) := div_le_div₀ hn₀.le (by linarith) (by positivity) hk.1
          _ = _ := by rw [← hS]; field_simp
      have hSlo : 80 * N k ^ (1 / 8 : ℝ) ≤ s / (2 * M) := by
        have he : s = N k ^ (3 / 8 : ℝ) * N k ^ (1 / 8 : ℝ) := by
          dsimp [s]
          rw [← Real.rpow_add hn₀]
          norm_num
        rw [he]
        apply (le_div_iff₀ (by positivity : 0 < 2 * M)).2
        nlinarith [mul_le_mul_of_nonneg_right hk₂ (by positivity : 0 ≤ N k ^ (1 / 8 : ℝ))]
      have hLayout : DustLayout D Q := by
        refine ⟨hQ₂, ⟨⌈ε ^ (-1 / 8 : ℝ)⌉₊, by dsimp [Q]; omega⟩, ?_⟩
        apply (le_div_iff₀ hQpos).2
        refine (mul_le_mul_of_nonneg_left hqN (by norm_num : (0 : ℝ) ≤ 20)).trans ?_
        calc
          _ = 80 * N k ^ (1 / 8 : ℝ) := by ring
          _ ≤ _ := hSlo.trans hDlo
      have h₁ := hmain (k + 1) Q arr t H ε ht hH hw₀' hLayout hε
      have h₂ := sum_dust_errors (show 1 ≤ N k by linarith) hM hw
        hk.1 hk.2.1 hDhi hZ (by positivity) hk.2.2 hH₀ hc hε hε₁ hεN
      change (∫ σ, shortCycleMass ε σ ∂permLaw (k + 1) arr t) ≤ _
      have hquarter : 1 / w ^ (1 / 4 : ℝ) ≤ Real.log w / w ^ (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_right hwLog (by positivity)
      have hChange :
          Real.exp H * (N k * t ^ 2 / Q + 1 / w ^ (1 / 4 : ℝ)) ≤
          Real.exp H * (N k * t ^ 2 / Q + Real.log w / w ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hquarter _) (Real.exp_pos H).le
      refine h₁.trans (le_trans ?_ ((mul_le_mul_of_nonneg_left h₂ hC.le).trans_eq (by ring)))
      apply mul_le_mul_of_nonneg_left _ hC.le
      change (Q * (w * Real.log w + 1) / N k + w ^ (-8 : ℤ) + Real.exp (-dustExceptionRate * H) +
        Real.exp H * (N k * t ^ 2 / Q + 1 / w ^ (1 / 4 : ℝ)) +
        Q * ε + H * w ^ (-1 / 2 : ℝ) + (D + 1) * Real.exp (-c * w ^ (1 / 4 : ℝ))) ≤ _
      exact add_le_add_left
        (add_le_add_left (add_le_add_left (add_le_add_right hChange _) _) _) _
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hs
  refine ⟨C * B, k₀ + 1, mul_pos hC hB, fun k ε hk => hk₀ k (by omega) ε⟩

end LuceCycles.Tier3
