/- SPDX-License-Identifier: Apache-2.0 -/
import OG.CoverRaiseLocal
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem exchange_paired {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : t.partner i = next i) :
    exchange t i = t := by
  have hq : t.partner (next i) = i := by rw [← hi,t.involutive]
  apply matching_eq
  funext z
  change (Equiv.swap i (next i)) (t.partner ((Equiv.swap i (next i)) z)) = t.partner z
  by_cases hz : z = i
  · subst z; rw [Equiv.swap_apply_left,hq,Equiv.swap_apply_left,hi]
  by_cases hzq : z = next i
  · subst z; rw [Equiv.swap_apply_right,hi,Equiv.swap_apply_right,hq]
  have hzi : t.partner z ≠ i := by
    intro h
    have hh := congrArg t.partner h
    rw [t.involutive,hi] at hh
    exact hzq hh
  have hzq' : t.partner z ≠ next i := by
    intro h
    have hh := congrArg t.partner h
    rw [t.involutive,hq] at hh
    exact hz hh
  rw [Equiv.swap_apply_of_ne_of_ne hz hzq,Equiv.swap_apply_of_ne_of_ne hzi hzq']

theorem exchange_nonliftable_le {N : ℕ} (t : Matching N) (i : Fin (2*N))
    (hn : ¬ liftable t i) : xing (exchange t i) ≤ xing t := by
  by_cases hp : t.partner i = next i
  · rw [exchange_paired t i hp]
  have hc : Raw.stateC t.encode i.val = false := by
    simpa only [Raw.stateC,encode_length,encode_get,beq_eq_false_iff_ne,← Fin.val_inj,next] using hp
  have hb : stateB t i := by
    simp only [liftable,Raw.liftable,hc,Bool.not_false,Bool.true_and,Bool.not_eq_true'] at hn
    unfold stateB
    cases he : Raw.stateB t.encode i.val <;> simp_all
  have hh := (trichotomy t i).2.1 hb
  omega

theorem cover_raise_all {N : ℕ} (s t : Matching N) (hst : Covers s t)
    (hn : ¬ Adjacent s t) (i : Fin (2*N)) (hs : liftable s i) :
    liftable t i ∧ Covers (exchange s i) (exchange t i) := by
  obtain ⟨D⟩ := coverPair_exists s t hst
  have hnot : ¬(i ∈ ({D.u,D.v,D.r,D.w} : Finset _) ∧ next i ∈ ({D.u,D.v,D.r,D.w} : Finset _)) := by
    rintro ⟨hi,hq⟩
    exact hn ⟨i,hs,D.both_adjacent i hs hi hq⟩
  have hr := D.exchange_resolves i hnot
  have hcount := resolves_decrease (exchange s i) (exchange t i) hr
  have hx := xing_raise s i hs
  have ht : liftable t i := by
    by_contra h
    have hl := exchange_nonliftable_le t i h
    have hh := hst.2
    omega
  refine ⟨ht,hr,?_⟩
  rw [xing_raise s i hs,xing_raise t i ht]
  have hh := hst.2
  omega

end OG.L1
