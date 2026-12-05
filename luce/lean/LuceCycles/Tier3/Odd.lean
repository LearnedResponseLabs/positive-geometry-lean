-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier3.Elementary

open Filter MeasureTheory Equiv Equiv.Perm
open scoped Topology

namespace LuceCycles.Tier3

theorem oddCycles_le_oddPoints {n : ℕ} (σ : Perm (Fin n)) : oddCycles σ ≤ oddPoints σ := by
  classical
  let F := σ.supportᶜ
  let C := σ.cycleFactorsFinset.filter (fun c => c.support.card % 2 = 1)
  let U := (Finset.univ : Finset (Fin n)).filter fun s => cycleLength σ s % 2 = 1
  let A := U.filter (· ∈ σ.support)
  have hF : F ⊆ U := by
    intro s hs
    have hs' : s ∉ σ.support := Finset.mem_compl.mp hs
    simp [U, Tier1.cycleLength_of_fixed σ s hs']
  have hcount : oddCycles σ = C.card + F.card := by
    have hRep : ((Multiset.replicate (n - σ.support.card) (1 : ℕ)).filter fun k => k % 2 = 1) =
        Multiset.replicate (n - σ.support.card) 1 := by
      apply Multiset.filter_eq_self.mpr
      intro k hk
      rw [(Multiset.mem_replicate.mp hk).2]
    rw [show F.card = n - σ.support.card by simp only [F, Finset.card_compl, Fintype.card_fin]]
    simp only [oddCycles, cycleLengths, cycleType, Multiset.filter_add, Multiset.card_add,
      Multiset.filter_map, Multiset.card_map, Fintype.card_fin, hRep, Multiset.card_replicate]
    rfl
  have hrep (c : C) : ∃ s, s ∈ (c : Perm (Fin n)).support :=
    (mem_cycleFactorsFinset_iff.mp (Finset.mem_filter.mp c.property).1).1.nonempty_support
  let rep (c : C) := (hrep c).choose
  have hfactor (c : C) : (c : Perm (Fin n)) = σ.cycleOf (rep c) :=
    cycle_is_cycleOf (hrep c).choose_spec (Finset.mem_filter.mp c.property).1
  have hmem (c : C) : rep c ∈ A := by
    have hcs : rep c ∈ σ.support := mem_cycleFactorsFinset_support_le
      (Finset.mem_filter.mp c.property).1 (hrep c).choose_spec
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hcs⟩
    rw [Tier1.cycleLength_eq_support σ _ hcs, ← hfactor c]
    exact (Finset.mem_filter.mp c.property).2
  let f (c : C) : A := ⟨rep c, hmem c⟩
  have hinj : Function.Injective f := by
    intro c c' he
    have h := congrArg Subtype.val he
    change rep c = rep c' at h
    apply Subtype.ext
    rw [hfactor c, hfactor c', h]
  have hCA : C.card ≤ A.card := by simpa using Fintype.card_le_of_injective f hinj
  have hdis : Disjoint A F := by
    refine Finset.disjoint_left.mpr fun s hs hf => ?_
    exact (Finset.mem_compl.mp hf) (Finset.mem_filter.mp hs).2
  rw [hcount]
  apply (Nat.add_le_add_right hCA F.card).trans
  rw [← Finset.card_union_of_disjoint hdis]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hF)

private theorem odd_fraction_limit (hOdd : Statements.prop_odd) (d : ℕ → ℝ)
    (hd : slopeSequence d) (hAbove : AboveThreshold d) :
    InProbability (pathLaws .fastLast d) (fun k σ => (oddPoints σ : ℝ) / (k + 1)) 0 := by
  obtain ⟨hFixed, W, C, hW, hC, hWide⟩ := hOdd
  let d₀ := (max W 1)⁻¹
  have hmax : 1 ≤ max W 1 := le_max_right _ _
  have hd₀ : slopeRange d₀ :=
    ⟨by dsimp [d₀]; positivity, by simpa [d₀] using inv_anti₀ zero_lt_one hmax⟩
  obtain ⟨B, hB⟩ := hFixed d₀ hd₀
  intro ε hε
  have hN : Tendsto (fun k : ℕ => (ε * ((k : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop hε).inv_tendsto_atTop
  have hZ : Tendsto (fun k => (ε * positiveSizes (scaleAt d) k)⁻¹) atTop (𝓝 0) :=
    (hAbove.const_mul_atTop hε).inv_tendsto_atTop
  have hlim : Tendsto (fun k : ℕ => max 0 B * (ε * ((k : ℝ) + 1))⁻¹ +
      C * (ε * positiveSizes (scaleAt d) k)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hN.const_mul (max 0 B)).add (hZ.const_mul C)
  apply Tier1.tendsto_chance_zero (fun _ => Tier1.chance_nonneg _ _) hlim
  filter_upwards [] with k
  have hn : 0 < k + 1 := Nat.succ_pos k
  have hnr : 0 < (k : ℝ) + 1 := by positivity
  have hdk := hd (k + 1) hn
  let μ := permLaw (k + 1) .fastLast (d (k + 1))
  have hm : chance μ {σ | ε < |(oddPoints σ : ℝ) / ((k : ℝ) + 1) - 0|} ≤
      (∫ σ, (oddPoints σ : ℝ) ∂μ) / (ε * ((k : ℝ) + 1)) := by
    apply Tier1.chance_le_integral_div (mul_pos hε hnr) Integrable.of_finite (fun _ => by positivity)
    intro σ hσ
    change ε < |(oddPoints σ : ℝ) / ((k : ℝ) + 1) - 0| at hσ
    rw [sub_zero, abs_of_nonneg (by positivity), lt_div_iff₀ hnr] at hσ
    exact hσ.le
  change chance μ _ ≤ _
  apply hm.trans
  have hright : 0 ≤ C * (ε * positiveSizes (scaleAt d) k)⁻¹ := by
    dsimp [positiveSizes, scaleAt]
    positivity
  have hleft : 0 ≤ max 0 B * (ε * ((k : ℝ) + 1))⁻¹ := by positivity
  by_cases hsmall : d (k + 1) ≤ d₀
  · have hw : W ≤ width (d (k + 1)) := by
      apply (le_max_left _ _).trans
      simpa [d₀, width] using inv_anti₀ hdk.1 hsmall
    calc
      _ ≤ (C * width (d (k + 1)) ^ 2) / (ε * ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (hWide _ _ hn hdk hw) (by positivity)
      _ = C * (ε * positiveSizes (scaleAt d) k)⁻¹ := by
        simp [width_sq, positiveSizes, scaleAt, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      _ ≤ _ := le_add_of_nonneg_left hleft
  · have hbound := hB (k + 1) (d (k + 1)) hn (le_of_not_ge hsmall) hdk.2
    calc
      _ ≤ max 0 B / (ε * ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (hbound.trans (le_max_right _ _)) (by positivity)
      _ ≤ _ := by simpa only [div_eq_mul_inv] using le_add_of_nonneg_right hright

theorem odd_from_prop : Statements.prop_odd → Statements.thm_odd := by
  intro hOdd
  have hLimit := odd_fraction_limit hOdd
  obtain ⟨hFixed, W, C, hW, hC, hWide⟩ := hOdd
  have hMean (d : ℝ) (hd : slopeRange d) : ∃ B : ℝ, ∀ n : ℕ, 0 < n →
      (∫ σ, (oddPoints σ : ℝ) ∂permLaw n .fastLast d) ≤ B := by
    obtain ⟨B, hB⟩ := hFixed d hd
    exact ⟨B, fun n hn => hB n d hn le_rfl hd.2⟩
  refine ⟨hMean, ?_, ?_, hLimit⟩
  · intro d hd ε hε
    obtain ⟨B, hB⟩ := hMean d hd
    obtain ⟨M, hM⟩ := exists_nat_gt (max 0 B / ε)
    have hM₀ : 0 < (M : ℝ) := lt_of_le_of_lt (by positivity) hM
    have hM' : B / (M : ℝ) < ε := (div_lt_iff₀ hM₀).mpr
      ((le_max_right 0 B).trans_lt (by
        have h := (div_lt_iff₀ hε).mp hM
        rwa [mul_comm] at h))
    refine ⟨M, Eventually.of_forall fun k => ?_⟩
    calc
      _ ≤ (∫ σ, (oddPoints σ : ℝ) ∂permLaw (k + 1) .fastLast d) / M := by
        apply Tier1.chance_le_integral_div hM₀ Integrable.of_finite (fun _ => by positivity)
        intro σ hs
        exact_mod_cast (show M < oddCycles σ from hs).le.trans (oddCycles_le_oddPoints σ)
      _ ≤ B / M := div_le_div_of_nonneg_right (hB (k + 1) (Nat.succ_pos k)) hM₀.le
      _ < ε := hM'
  · refine ⟨C, W⁻¹, hC, inv_pos.mpr hW, fun n d hn hd hsmall => ?_⟩
    rw [← width_sq]
    apply hWide n d hn hd
    simpa [width] using inv_anti₀ hd.1 hsmall

end LuceCycles.Tier3
