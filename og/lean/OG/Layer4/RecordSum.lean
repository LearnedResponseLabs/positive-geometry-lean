/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.FacetCount
import OG.Layer4.Counts
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L4

lemma vCount_range (N : ℕ) : vCount N = ∑ p ∈ Finset.range N, mu N (p+1) := by
  symm
  unfold vCount
  apply Finset.sum_bij (fun p _ => p+1)
  · intro p hp; simp only [Finset.mem_Icc]; have := Finset.mem_range.mp hp; omega
  · intro p hp q hq he; omega
  · intro p hp
    have hp' := Finset.mem_Icc.mp hp
    exact ⟨p-1,Finset.mem_range.mpr (by omega),by omega⟩
  · intro p hp; rfl

lemma mu_inner (N p : ℕ) (hp : p < N) : mu (N+2) (p+2) = mu N (p+1)+1 := by
  unfold mu
  omega

lemma vCount_step_two (N : ℕ) : vCount (N+2) = vCount N+N := by
  rw [vCount_range, Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [show mu (N+2) 1 = 0 by simp [mu],
    show mu (N+2) (N+1+1) = 0 by simp [mu], add_zero, zero_add]
  rw [vCount_range]
  calc
    _ = ∑ p ∈ Finset.range N, (mu N (p+1)+1) := by
      apply Finset.sum_congr rfl
      intro p hp
      simpa only [Nat.add_assoc] using mu_inner N p (Finset.mem_range.mp hp)
    _ = _ := by simp [Finset.sum_add_distrib]

lemma vCount_blocks (N : ℕ) : vCount N = ∑ h ∈ Finset.range N, h/2 := by
  induction N using Nat.twoStepInduction with
  | zero => simp [vCount]
  | one => simp [vCount,mu]
  | more N ih0 ih1 =>
    rw [vCount_step_two,ih0,Finset.sum_range_succ,Finset.sum_range_succ]
    have he : N/2+(N+1)/2 = N := by omega
    omega

lemma spikeCount_staircase (N : ℕ) : spikeCount (staircase N) = vCount N := by
  have he : (spikeCount (staircase N) : ℤ) = ∑ h ∈ Finset.range N, Int.ofNat (h/2) := by
    rw [spike_count_sum, staircase_length, triangular_sum]
    apply Finset.sum_congr rfl
    intro h hh
    by_cases hz : h = 0
    · subst h; simp
    · have hh1 : 1 ≤ h := by omega
      have hN : h < N := Finset.mem_range.mp hh
      rw [← parity_sum h]
      apply Finset.sum_congr rfl
      intro t ht
      have hth : t < h := Finset.mem_range.mp ht
      obtain ⟨hm,hg⟩ := staircase_lookup N h t hN (Finset.mem_range.mp ht)
      rw [List.getElem?_eq_getElem hm]
      by_cases hp : (2*h-1-t)%2=0
      · have ht1 : t%2=1 := by omega
        simp [hg,hp,ht1]
      · have ht0 : t%2=0 := by omega
        simp [hg,hp,ht0]
  rw [vCount_blocks]
  simp only [Int.ofNat_eq_natCast] at he
  exact_mod_cast he

lemma record_sum_candidate (N : ℕ) (hN : 3 ≤ N) :
    spikeCount (staircase N) = vCount N ∧
    ∑ j : Fin N, (record (staircase N) (cycInterval N j.val N)).card = N.choose 2+N*vCount N := by
  refine ⟨spikeCount_staircase N, ?_⟩
  have hj (j : Fin N) : (record (staircase N) (cycInterval N j.val N)).card =
      pairCount N j + vCount N := by
    have he := record_count_candidate (staircase N) (cycInterval N j.val N)
    rw [(cj_staircase_candidate N hN j).1,spikeCount_staircase] at he
    omega
  simp_rw [hj]
  rw [Finset.sum_add_distrib, pair_count_sum]
  simp

end OG.L4
