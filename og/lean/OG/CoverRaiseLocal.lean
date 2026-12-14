/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ResolutionTransport
import OG.SwapCrossing
import OG.CoverPair
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem CoverPair.exchange_resolves {N : ℕ} {s t : Matching N} (D : CoverPair s t)
    (i : Fin (2*N))
    (hn : ¬(i ∈ ({D.u,D.v,D.r,D.w} : Finset _) ∧ next i ∈ ({D.u,D.v,D.r,D.w} : Finset _))) :
    Resolves (exchange s i) (exchange t i) := by
  let e := Equiv.swap i (next i)
  have hcross : crosses (e D.u) (e D.r) (e D.v) (e D.w) := by
    have hw := swap_cross_weight i D.u D.r D.v D.w D.hur D.huv D.huw D.hvr.symm D.hrw D.hvw
      (by simpa only [Finset.mem_insert,Finset.mem_singleton,or_assoc,or_comm,or_left_comm] using hn)
    have hw1 : crossWeight (D.u.val,D.r.val) (D.v.val,D.w.val) = 1 := if_pos D.upper_cross
    rw [hw1] at hw
    change (if Raw.crosses ((e D.u).val,(e D.r).val) ((e D.v).val,(e D.w).val) then 1 else 0) = 1 at hw
    unfold crosses
    split_ifs at hw with h
    · exact h
  have pair (M : Matching N) (a b : Fin (2*N)) (h : M.partner a = b) :
      (exchange M i).partner (e a) = e b := by
    change e (M.partner (e (e a))) = e b
    rw [show e (e a) = a from Equiv.swap_apply_self _ _ _,h]
  apply resolves_of_crossing_pair (exchange s i) (exchange t i) (e D.u) (e D.v) (e D.r) (e D.w)
    hcross (pair s _ _ D.su) (pair s _ _ D.sr) (pair t _ _ D.tu) (pair t _ _ D.tv)
  intro z hz
  have hez : e z ∉ ({D.u,D.v,D.r,D.w} : Finset _) := by
    intro hh
    have hz' : e (e z) ∈ ({e D.u,e D.v,e D.r,e D.w} : Finset _) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hh ⊢
      rcases hh with hh | hh | hh | hh <;> rw [hh] <;> tauto
    apply hz
    simpa only [e,Equiv.swap_apply_self] using hz'
  change e (s.partner (e z)) = e (t.partner (e z))
  rw [D.rest (e z) hez]

theorem CoverPair.upper_not_adjacent {N : ℕ} {s t : Matching N} (D : CoverPair s t)
    (i : Fin (2*N)) (hi : i ∈ ({D.u,D.v,D.r,D.w} : Finset _)) : t.partner i ≠ next i := by
  have tr : t.partner D.r = D.u := by rw [← D.tu,t.involutive]
  have tw : t.partner D.w = D.v := by rw [← D.tv,t.involutive]
  have hc := D.upper_cross
  have hcs : crosses D.v D.w D.u D.r := by
    simpa only [crosses,raw_cross_symm] using hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · intro h; rw [D.tu] at h; rw [h] at hc; exact adjacent_no_cross _ _ _ hc
  · intro h; rw [D.tv] at h; rw [h] at hcs; exact adjacent_no_cross _ _ _ hcs
  · intro h; rw [tr] at h; rw [crosses_swap_left,h] at hc; exact adjacent_no_cross _ _ _ hc
  · intro h; rw [tw] at h; rw [crosses_swap_left,h] at hcs; exact adjacent_no_cross _ _ _ hcs

theorem CoverPair.both_adjacent {N : ℕ} {s t : Matching N} (D : CoverPair s t)
    (i : Fin (2*N)) (hs : liftable s i)
    (hi : i ∈ ({D.u,D.v,D.r,D.w} : Finset _))
    (hq : next i ∈ ({D.u,D.v,D.r,D.w} : Finset _)) : t = exchange s i := by
  have sv : s.partner D.v = D.u := by rw [← D.su,s.involutive]
  have sw : s.partner D.w = D.r := by rw [← D.sr,s.involutive]
  have tr : t.partner D.r = D.u := by rw [← D.tu,t.involutive]
  have tw : t.partner D.w = D.v := by rw [← D.tv,t.involutive]
  have hp := liftable_not_paired s i hs
  have ht := D.upper_not_adjacent i hi
  have hne := next_ne i
  have hpos : (i = D.u ∧ next i = D.w) ∨ (i = D.v ∧ next i = D.r) ∨
      (i = D.r ∧ next i = D.v) ∨ (i = D.w ∧ next i = D.u) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hq
    rcases hi with hi | hi | hi | hi <;> rcases hq with hq | hq | hq | hq
    all_goals first
    | exact Or.inl ⟨hi,hq⟩
    | exact Or.inr (Or.inl ⟨hi,hq⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨hi,hq⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨hi,hq⟩))
    | (exfalso; rw [hq,hi] at hp ht hne; simp only [D.su,D.sr,sv,sw,D.tu,D.tv,tr,tw,ne_eq,eq_self_iff_true,not_true_eq_false] at hp ht hne <;> contradiction)
  have hF (v) (hv : v ∈ ({D.u,D.v,D.r,D.w} : Finset _)) :
      s.partner v ∈ ({D.u,D.v,D.r,D.w} : Finset _) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [D.su,D.sr,sv,sw]
  apply matching_eq
  funext z
  by_cases hz : z ∈ ({D.u,D.v,D.r,D.w} : Finset _)
  · change t.partner z = (Equiv.swap i (next i)) (s.partner ((Equiv.swap i (next i)) z))
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hpos with ⟨hi,hq⟩ | ⟨hi,hq⟩ | ⟨hi,hq⟩ | ⟨hi,hq⟩
    all_goals rcases hz with rfl | rfl | rfl | rfl
    all_goals rw [hq,hi]
    all_goals simp only [Equiv.swap_apply_def,D.su,D.sr,sv,sw,D.tu,D.tv,tr,tw,
      D.huv,D.hur,D.huw,D.hvr,D.hvw,D.hrw,Ne.symm D.huv,Ne.symm D.hur,Ne.symm D.huw,
      Ne.symm D.hvr,Ne.symm D.hvw,Ne.symm D.hrw,if_true,if_false,eq_self_iff_true]
  · have hzi : z ≠ i := fun h => hz (h.symm ▸ hi)
    have hzq : z ≠ next i := fun h => hz (h.symm ▸ hq)
    have hpz : s.partner z ∉ ({D.u,D.v,D.r,D.w} : Finset _) := by
      intro hh
      have hh' := hF _ hh
      rw [s.involutive] at hh'
      exact hz hh'
    rw [exchange_other s i z hzi hzq (fun h => hpz (h.symm ▸ hi)) (fun h => hpz (h.symm ▸ hq))]
    exact (D.rest z hz).symm

end OG.L1
