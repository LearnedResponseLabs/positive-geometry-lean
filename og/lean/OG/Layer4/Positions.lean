/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4Defs
import Mathlib.Tactic
import Mathlib.Data.List.GetD
set_option backward.isDefEq.respectTransparency false
namespace OG.L4

lemma staircaseNat_step (N : ℕ) :
    staircaseNat (N+1) = staircaseNat N ++ (List.range N).map (fun t => 2*N-1-t) := by
  by_cases h : N = 0
  · subst N; decide
  · simp [staircaseNat, List.range_succ, List.flatMap_append, h]

lemma staircaseNat_length (N : ℕ) : (staircaseNat N).length = N.choose 2 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [staircaseNat_step, List.length_append, List.length_map, List.length_range, ih]
    simpa [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

lemma staircaseNat_bound (N : ℕ) : ∀ g ∈ staircaseNat N, g < 2*N := by
  intro g hg
  obtain ⟨h, hh, hg⟩ := List.mem_flatMap.mp hg
  have hhN : h < N := List.mem_range.mp hh
  by_cases hz : h = 0
  · simp [hz] at hg
  · simp only [if_neg hz] at hg
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    omega

lemma toGaps_values (N : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < 2*N) :
    (toGaps N xs).map Fin.val = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < 2*N := h x (by simp)
    have ht : ∀ y ∈ xs, y < 2*N := fun y hy => h y (by simp [hy])
    simpa only [toGaps, List.filterMap_cons, dif_pos hx, List.map_cons, Fin.val_mk,
      List.cons.injEq, true_and] using ih ht

lemma staircase_values (N : ℕ) : (staircase N).map Fin.val = staircaseNat N :=
  toGaps_values N _ (staircaseNat_bound N)

lemma staircase_length (N : ℕ) : (staircase N).length = N.choose 2 := by
  have h := congrArg List.length (staircase_values N)
  simpa only [List.length_map, staircaseNat_length] using h

lemma staircaseNat_lookup (N h t : ℕ) (hh : h < N) (ht : t < h) :
    (staircaseNat N)[h.choose 2+t]? = some (2*h-1-t) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [staircaseNat_step]
    by_cases he : h = N
    · subst h
      rw [List.getElem?_append_right (by rw [staircaseNat_length]; omega)]
      simp [staircaseNat_length, ht]
    · have hh' : h < N := by omega
      have hb : h.choose 2+t < (staircaseNat N).length := by
        rw [staircaseNat_length]
        have hm := Nat.choose_le_choose 2 (by omega : h+1 ≤ N)
        have hr : (h+1).choose 2 = h.choose 2+h := by
          simp [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
        omega
      rw [List.getElem?_append_left hb]
      exact ih hh'

lemma staircase_lookup (N h t : ℕ) (hh : h < N) (ht : t < h) :
    ∃ hm : h.choose 2+t < (staircase N).length,
      ((staircase N)[h.choose 2+t]).val = 2*h-1-t := by
  have hn := staircaseNat_lookup N h t hh ht
  have hv := congrArg (fun xs : List ℕ => xs[h.choose 2+t]?) (staircase_values N)
  rw [List.getElem?_map, hn] at hv
  cases he : (staircase N)[h.choose 2+t]? with
  | none => simp [he] at hv
  | some g =>
    obtain ⟨hm, hg⟩ := List.getElem?_eq_some_iff.mp he
    refine ⟨hm, ?_⟩
    simpa only [he, Option.map_some, Option.some.injEq, ← hg] using hv

lemma staircase_positions_candidate (N : ℕ) (hN : 3 ≤ N) :
    (∀ j c, 1 ≤ j → j + 1 ≤ N → c ≤ min (N - 1 - j) (j - 1) →
      ∃ h : posE j c - 1 < (staircase N).length, ((staircase N)[posE j c - 1]).val = 2 * j - 1) ∧
    (∀ p c, 1 ≤ p → p ≤ N → c < mu N p →
      ∃ h : posS p c - 1 < (staircase N).length, ((staircase N)[posS p c - 1]).val = 2 * p - 2) ∧
    (∀ q, 1 ≤ q → q ≤ N.choose 2 →
      (∃ j c, 1 ≤ j ∧ j + 1 ≤ N ∧ c ≤ min (N - 1 - j) (j - 1) ∧ posE j c = q) ∨
      (∃ p c, 1 ≤ p ∧ p ≤ N ∧ c < mu N p ∧ posS p c = q)) := by
  constructor
  · intro j c hj hjN hc
    have hh : j+c < N := by omega
    have ht : 2*c < j+c := by omega
    obtain ⟨hm, hv⟩ := staircase_lookup N (j+c) (2*c) hh ht
    have he : posE j c-1 = (j+c).choose 2+2*c := by unfold posE; omega
    refine ⟨by omega, ?_⟩
    simpa only [he] using hv.trans (by omega : 2*(j+c)-1-2*c = 2*j-1)
  constructor
  · intro p c hp hpN hc
    unfold mu at hc
    obtain ⟨hm, hv⟩ := staircase_lookup N (p+c) (2*c+1) (by omega) (by omega)
    have he : posS p c-1 = (p+c).choose 2+(2*c+1) := by unfold posS; omega
    refine ⟨by omega, ?_⟩
    simpa only [he] using hv.trans (by omega : 2*(p+c)-1-(2*c+1) = 2*p-2)
  · intro q hq hqN
    have hq' : q-1 < (staircaseNat N).length := by rw [staircaseNat_length]; omega
    have decomp : ∀ N q, q < (staircaseNat N).length →
        ∃ h t, h < N ∧ t < h ∧ q = h.choose 2+t := by
      intro n
      induction n with
      | zero => simp [staircaseNat]
      | succ n ih =>
        intro q hq
        by_cases hb : q < (staircaseNat n).length
        · obtain ⟨h,t,hh,ht,he⟩ := ih q hb
          exact ⟨h,t,by omega,ht,he⟩
        · refine ⟨n,q-(staircaseNat n).length, by omega, ?_, ?_⟩
          · rw [staircaseNat_step, List.length_append, List.length_map, List.length_range] at hq
            omega
          · rw [staircaseNat_length] at *; omega
    obtain ⟨h,t,hh,ht,he⟩ := decomp N (q-1) hq'
    by_cases ht0 : t % 2 = 0
    · apply Or.inl
      refine ⟨h-t/2,t/2,by omega,by omega,by omega,?_⟩
      unfold posE
      have heh : h-t/2+t/2 = h := by omega
      rw [heh]
      omega
    · apply Or.inr
      refine ⟨h-t/2,t/2,by omega,by omega,?_,?_⟩
      · unfold mu; omega
      · unfold posS
        have heh : h-t/2+t/2 = h := by omega
        rw [heh]
        omega

end OG.L4
