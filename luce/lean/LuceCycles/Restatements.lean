-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.SpecialFunctions.Exp
import LuceCycles.Statements.Section05
import LuceCycles.Statements.Section11

open MeasureTheory
open scoped BigOperators

namespace LuceCycles

open Statements

def seedIrregularEnvelope (p : RegularParameters) : Prop :=
  ∀ δ > (0 : ℝ), ∃ Cδ > (0 : ℝ),
    ∀ d : ℝ, slopeRange d → p.minWidth ≤ width d →
      ∃ pTail : ℕ → ℝ, (∀ M, 0 ≤ pTail M) ∧
        (∀ (m q N : ℕ) (f : SquareFiltration), 1 ≤ N → RunInBulk p m q N d f →
          irregularTail p m q N d δ f ≤ pTail N) ∧
        (let f := fun N : ℕ => sSup {r : ℝ | ∃ M : ℕ,
           ((N + 1 : ℕ) : ℝ) / 2 ≤ M ∧ M ≤ N + 1 ∧ r = pTail M}
         Summable f ∧ (∑' N, f N) ≤ Cδ * width d ^ 2)

def seed_lem_bins : Prop :=
  ∃ c C A₁ c₁ W : ℝ, 0 < c ∧ 0 < C ∧ 0 < A₁ ∧ 0 < c₁ ∧ Real.exp 2 ≤ W ∧
    (∀ (n : ℕ) (d : ℝ) (arr : Arrangement), 2 ≤ n → slopeRange d →
      let D := span n d
      let w := width d
      let X : ℝ := suffixIndex w
      let μ := clocksLaw n arr d
      let m := binMean n arr d
      20 ≤ D → W ≤ w →
      (∀ I, ValidBin D w I → (I = .early ∨ ∃ h h', I = .log h h') →
        c * w ≤ m I ∧ m I ≤ C * w) ∧
      (∀ x : ℕ, 1 ≤ x → x < suffixIndex w →
        c * w * Real.exp (-(x : ℝ)) / x ≤ m (.late x) ∧
        m (.late x) ≤ C * w * Real.exp (-(x : ℝ)) / x ∧
        c * Real.sqrt w / Real.log w ≤ m (.late x)) ∧
      m .suffix ≤ C * w * Real.exp (-X) / X ∧
      (∀ I, ValidBin D w I → I ≠ .suffix →
        ∃ J : Set (Fin n), Set.OrdConnected J ∧ c * m I ≤ (J.ncard : ℝ) ∧
          chance μ {t | ∃ j ∈ J, orderedTime t j ∉ binTimes D w I} ≤
            C * Real.exp (-c * m I) ∧
          ∀ j ∈ J, BinRankRange d A₁ I j) ∧
      (∀ H > (0 : ℝ),
        (∀ (t : Clocks n) (i : Fin n),
          t i ∈ binTimes D w .suffix → RevisedExceptionalIn arr d H .suffix t i) ∧
        (1 ≤ H → ∀ (t : Clocks n) (i : Fin n), ¬ RevisedExceptionalIn arr d H .early t i) ∧
        ∀ layout : Set TimeBin, (∀ I ∈ layout, ValidBin D w I) →
          (∀ t > (0 : ℝ), ∃! I, I ∈ layout ∧ t ∈ binTimes D w I) →
          (∀ i : Fin n,
            chance μ {t | ∃ I ∈ layout, I ≠ .suffix ∧ RevisedExceptionalIn arr d H I t i} ≤
              Real.exp (-c₁ * H)) ∧
          (∫ t, (Set.ncard {i : Fin n | t i ∈ binTimes D w .suffix ∨
            ∃ I ∈ layout, RevisedExceptionalIn arr d H I t i} : ℝ) / n ∂μ) ≤
              Real.exp (-c₁ * H) + C * w * Real.exp (-X) / (X * n))) ∧
    (∀ δ > (0 : ℝ), ∃ H₀ cδ Cδ : ℝ, 0 < H₀ ∧ 0 < cδ ∧ 0 < Cδ ∧
    ∀ (n : ℕ) (d : ℝ) (arr : Arrangement) (H : ℝ) (I : TimeBin),
      2 ≤ n → slopeRange d → 20 ≤ span n d → W ≤ width d → H₀ ≤ H →
      ValidBin (span n d) (width d) I → I ≠ .suffix →
      let m := binMean n arr d I
      chance (clocksLaw n arr d)
        {t | δ * m < (Set.ncard {i | RevisedExceptionalIn arr d H I t i} : ℝ)} ≤
          Cδ * Real.exp (-cδ * m))

/-- `seedIrregularEnvelope` is a historical comparison proposition, not an asserted
current paper statement. This implication assumes it: a width cutoff uniform in δ
also gives a cutoff for each fixed δ. -/
theorem IrregularEnvelope_of_seed : ∀ p, seedIrregularEnvelope p → IrregularEnvelope p := by
  intro p h δ hδ
  exact ⟨p.minWidth, le_rfl, h δ hδ⟩

/-- `seed_lem_bins` is a historical comparison proposition, not an asserted current
paper statement. This implication assumes it: the exception estimates for all
positive H imply the estimates for H at least one. -/
theorem lem_bins_of_seed : seed_lem_bins → lem_bins := by
  rintro ⟨c, C, A₁, c₁, W, hc, hC, hA₁, hc₁, hW, hbins, hlarge⟩
  refine ⟨c, C, A₁, c₁, W, hc, hC, hA₁, hc₁, hW, ?_, hlarge⟩
  intro n d arr hn hd
  dsimp only
  intro hD hw
  obtain ⟨hmean, hlate, hsuffix, hintervals, hexceptions⟩ := hbins n d arr hn hd hD hw
  refine ⟨hmean, hlate, hsuffix, hintervals, ?_⟩
  intro H hH
  obtain ⟨hsuffixH, hearly, hlayout⟩ := hexceptions H hH
  exact ⟨hsuffixH, hearly, fun _ => hlayout⟩

/-- Lemma 11.1. The exponential estimate for the irregular count. -/
def FreqTail (p : RegularParameters) : Prop :=
  ∀ δ > (0 : ℝ), ∃ w₀ cδ Cδ : ℝ, p.minWidth ≤ w₀ ∧ 0 < cδ ∧ 0 < Cδ ∧
    ∀ (m q N : ℕ) (d : ℝ) (f : SquareFiltration), slopeRange d → w₀ ≤ width d →
      1 ≤ N → RunInBulk p m q N d f →
      irregularTail p m q N d δ f ≤ Cδ * Real.exp (-cδ * N / width d ^ 2)

/-- The exponential estimate gives the summable envelope of Lemma 6.3. -/
theorem envelope_of_freqTail : ∀ p, FreqTail p → IrregularEnvelope p := by
  intro p h δ hδ
  obtain ⟨w₀, c, C, hw₀, hc, hC, htail⟩ := h δ hδ
  refine ⟨w₀, hw₀, 2 * C / c, by positivity, ?_⟩
  intro d hd hw
  have hwPos : 0 < width d := inv_pos.mpr hd.1
  have hwSq : 0 < width d ^ 2 := pow_pos hwPos _
  let pTail (M : ℕ) := C * Real.exp (-c * M / width d ^ 2)
  have hTailNonneg (M : ℕ) : 0 ≤ pTail M := mul_nonneg hC.le (Real.exp_pos _).le
  refine ⟨pTail, hTailNonneg, fun m q N f hN hbulk => htail m q N d f hd hw hN hbulk, ?_⟩
  let a := c / (2 * width d ^ 2)
  have ha : 0 < a := div_pos hc (by positivity)
  let terms (N : ℕ) : Set ℝ := {r | ∃ M : ℕ,
    ((N + 1 : ℕ) : ℝ) / 2 ≤ M ∧ M ≤ N + 1 ∧ r = pTail M}
  let g (N : ℕ) := C * Real.exp (-a) * Real.exp (-a) ^ N
  change Summable (fun N => sSup (terms N)) ∧
    (∑' N, sSup (terms N)) ≤ 2 * C / c * width d ^ 2
  have hTerm (N : ℕ) : pTail (N + 1) ∈ terms N := by
    exact ⟨N + 1, by linarith [Nat.cast_nonneg (α := ℝ) (N + 1)], le_rfl, rfl⟩
  have hPointwise (N M : ℕ) (hM : ((N + 1 : ℕ) : ℝ) / 2 ≤ M) : pTail M ≤ g N := by
    have hExp : -c * (M : ℝ) / width d ^ 2 ≤ (N : ℝ) * (-a) + (-a) := by
      calc
        -c * (M : ℝ) / width d ^ 2 = -(c / width d ^ 2) * M := by ring
        _ ≤ -(c / width d ^ 2) * (((N + 1 : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonpos_left hM (neg_nonpos.mpr (div_nonneg hc.le hwSq.le))
        _ = (N : ℝ) * (-a) + (-a) := by dsimp [a]; push_cast; ring
    calc
      pTail M ≤ C * Real.exp ((N : ℝ) * (-a) + (-a)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hC.le
      _ = g N := by rw [Real.exp_add, Real.exp_nat_mul]; unfold g; ring
  have hUpper (N : ℕ) (r : ℝ) (hr : r ∈ terms N) : r ≤ g N := by
    obtain ⟨M, hM, _, rfl⟩ := hr
    exact hPointwise N M hM
  have hBound (N : ℕ) : sSup (terms N) ≤ g N :=
    csSup_le ⟨pTail (N + 1), hTerm N⟩ (hUpper N)
  have hNonneg (N : ℕ) : 0 ≤ sSup (terms N) :=
    (hTailNonneg (N + 1)).trans (le_csSup ⟨g N, hUpper N⟩ (hTerm N))
  have hExpNegLtOne : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hRatio : ‖Real.exp (-a)‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hExpNegLtOne
  have hg : Summable g := (summable_geometric_of_norm_lt_one hRatio).mul_left _
  have hsum := hg.of_nonneg_of_le hNonneg hBound
  refine ⟨hsum, (hsum.tsum_le_tsum hBound hg).trans ?_⟩
  have hExpOne : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  have hDenom : a ≤ Real.exp a - 1 := by linarith [Real.add_one_le_exp a]
  calc
    (∑' N, g N) = (C * Real.exp (-a)) / (1 - Real.exp (-a)) := by
      unfold g
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hRatio, div_eq_mul_inv]
    _ = C / (Real.exp a - 1) := by
      apply (div_eq_div_iff (sub_pos.mpr hExpNegLtOne).ne' (sub_pos.mpr hExpOne).ne').mpr
      have hExpCancel : Real.exp (-a) * Real.exp a = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [mul_assoc, mul_sub, hExpCancel, mul_one]
    _ ≤ C / a := div_le_div_of_nonneg_left hC.le ha hDenom
    _ = 2 * C / c * width d ^ 2 := by
      dsimp only [a]
      field_simp

/-- Lemma 11.1's exponential estimate implies its envelope conjunct. -/
theorem lem_freq_iff : lem_freq ↔ ∃ p, p.Valid ∧ EncounterBounds p ∧ FreqTail p := by
  constructor
  · rintro ⟨p, hp, henc, _, htail⟩
    exact ⟨p, hp, henc, htail⟩
  · rintro ⟨p, hp, henc, htail⟩
    exact ⟨p, hp, henc, envelope_of_freqTail p htail, htail⟩

end LuceCycles

open LuceCycles LuceCycles.Statements

example : ∀ p, seedIrregularEnvelope p → IrregularEnvelope p := IrregularEnvelope_of_seed
example : seed_lem_bins → lem_bins := lem_bins_of_seed
example : ∀ p, FreqTail p → IrregularEnvelope p := envelope_of_freqTail
example : lem_freq ↔ ∃ p, p.Valid ∧ EncounterBounds p ∧ FreqTail p := lem_freq_iff
