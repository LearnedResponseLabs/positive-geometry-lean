/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ResolutionDecrease
import OG.BCIntervalCore
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace OG.L1

theorem resolves_of_crossing_pair {N : ℕ} (s t : Matching N) (u v r w : Fin (2*N))
    (hcross : crosses u r v w)
    (su : s.partner u = v) (sr : s.partner r = w)
    (tu : t.partner u = r) (tv : t.partner v = w)
    (hrest : ∀ z, z ∉ ({u,v,r,w} : Finset _) → s.partner z = t.partner z) :
    Resolves s t := by
  have sv : s.partner v = u := by rw [← su,s.involutive]
  have sw : s.partner w = r := by rw [← sr,s.involutive]
  have tr : t.partner r = u := by rw [← tu,t.involutive]
  have tw : t.partner w = v := by rw [← tv,t.involutive]
  simp only [crosses,Raw.crosses,min_def,max_def,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hcross
  split_ifs at hcross
  all_goals rcases hcross with hc | hc
  all_goals first
  | exact resolves_of_ordered s t u v r w (by omega) (by omega) (by omega) tu tv
      (Or.inl ⟨su,sr⟩) (by
        intro z hz
        apply hrest z
        simpa only [Finset.mem_insert,Finset.mem_singleton,not_or,and_assoc,and_comm,and_left_comm] using hz)
  | exact resolves_of_ordered s t u w r v (by omega) (by omega) (by omega) tu tw
      (Or.inr ⟨su,sw⟩) (by
        intro z hz
        apply hrest z
        simpa only [Finset.mem_insert,Finset.mem_singleton,not_or,and_assoc,and_comm,and_left_comm] using hz)
  | exact resolves_of_ordered s t v u w r (by omega) (by omega) (by omega) tv tu
      (Or.inl ⟨sv,sw⟩) (by
        intro z hz
        apply hrest z
        simpa only [Finset.mem_insert,Finset.mem_singleton,not_or,and_assoc,and_comm,and_left_comm] using hz)
  | exact resolves_of_ordered s t v r w u (by omega) (by omega) (by omega) tv tr
      (Or.inr ⟨sv,sr⟩) (by
        intro z hz
        apply hrest z
        simpa only [Finset.mem_insert,Finset.mem_singleton,not_or,and_assoc,and_comm,and_left_comm] using hz)
  | exact resolves_of_ordered s t r v u w (by omega) (by omega) (by omega) tr tv
      (Or.inr ⟨sr,sv⟩) (by
        intro z hz
        apply hrest z
        simpa only [Finset.mem_insert,Finset.mem_singleton,not_or,and_assoc,and_comm,and_left_comm] using hz)
  | exact resolves_of_ordered s t r w u v (by omega) (by omega) (by omega) tr tw
      (Or.inl ⟨sr,su⟩) (by
        intro z hz
        apply hrest z
        simpa only [Finset.mem_insert,Finset.mem_singleton,not_or,and_assoc,and_comm,and_left_comm] using hz)
  | exact resolves_of_ordered s t w u v r (by omega) (by omega) (by omega) tw tu
      (Or.inr ⟨sw,su⟩) (by
        intro z hz
        apply hrest z
        simpa only [Finset.mem_insert,Finset.mem_singleton,not_or,and_assoc,and_comm,and_left_comm] using hz)
  | exact resolves_of_ordered s t w r v u (by omega) (by omega) (by omega) tw tr
      (Or.inl ⟨sw,sv⟩) (by
        intro z hz
        apply hrest z
        simpa only [Finset.mem_insert,Finset.mem_singleton,not_or,and_assoc,and_comm,and_left_comm] using hz)

end OG.L1
