/- SPDX-License-Identifier: Apache-2.0 -/
import OG.CoverPair
set_option backward.isDefEq.respectTransparency false
namespace OG
open L1

theorem bc_nonbasis {N : ℕ} (s t : Matching N) (i : Fin (2*N))
    (hst : Covers s t) (hs : liftable s i) (ht : liftable t i) :
    ¬ IsBasis t (fPivotQ s i) := by
  intro hI
  obtain ⟨D⟩ := coverPair_exists s t hst
  let q := next i
  let d : Fin (2*N) → ℕ := fun v => Raw.step (2*N) q.val v.val
  have dinj : Function.Injective d := by
    intro a b he
    apply Fin.ext
    dsimp only [d] at he
    rw [step_formula q.isLt a.isLt,step_formula q.isLt b.isLt] at he
    have ha := a.isLt; have hb := b.isLt; have hq := q.isLt
    split_ifs at he <;> omega
  have dq : d q = 0 := by simp [d,Raw.step]
  have dp : d i = 2*N-1 := by
    dsimp only [d,q]
    rw [step_formula (next i).isLt i.isLt]
    have hi := i.isLt
    have hv := next_val i
    split_ifs at * <;> omega
  have dbound (v) : d v < 2*N := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
  have dle (v) : d v ≤ d i := by have := dbound v; omega
  have hba : d (s.partner q) < d (s.partner i) := liftable_order_next s i hs
  have hBA : d (t.partner q) < d (t.partner i) := liftable_order_next t i ht
  have hap : d (s.partner i) < d i := by
    have hn : d (s.partner i) ≠ d i := fun h => s.noFixed i (dinj h)
    have := dle (s.partner i)
    omega
  have hsv : s.partner D.v = D.u := by rw [← D.su,s.involutive]
  have hsw : s.partner D.w = D.r := by rw [← D.sr,s.involutive]
  have htr : t.partner D.r = D.u := by rw [← D.tu,t.involutive]
  have htw : t.partner D.w = D.v := by rw [← D.tv,t.involutive]
  have hiff (M : Matching N) (a b j : Fin (2*N)) (hab : M.partner a = b) :
      d j = d a ↔ d (M.partner j) = d b := by
    rw [dinj.eq_iff,dinj.eq_iff,← hab]
    exact M.involutive.injective.eq_iff.symm
  have hpa := And.intro (hiff s D.u D.v i D.su)
    (And.intro (hiff s D.v D.u i hsv) (And.intro (hiff s D.r D.w i D.sr) (hiff s D.w D.r i hsw)))
  have hqb := And.intro (hiff s D.u D.v q D.su)
    (And.intro (hiff s D.v D.u q hsv) (And.intro (hiff s D.r D.w q D.sr) (hiff s D.w D.r q hsw)))
  rw [dq] at hqb
  have hpA := And.intro (hiff t D.u D.r i D.tu).mp
    (And.intro (hiff t D.v D.w i D.tv).mp (And.intro (hiff t D.r D.u i htr).mp (hiff t D.w D.v i htw).mp))
  have hqB := And.intro (hiff t D.u D.r q D.tu).mp
    (And.intro (hiff t D.v D.w q D.tv).mp (And.intro (hiff t D.r D.u q htr).mp (hiff t D.w D.v q htw).mp))
  rw [dq] at hqB
  have hout (v : Fin (2*N)) (hu : d v ≠ d D.u) (hv : d v ≠ d D.v)
      (hr : d v ≠ d D.r) (hw : d v ≠ d D.w) : v ∉ ({D.u,D.v,D.r,D.w} : Finset _) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun h => hu (congrArg d h),fun h => hv (congrArg d h),fun h => hr (congrArg d h),fun h => hw (congrArg d h)⟩
  have hqout : 0 ≠ d D.u → 0 ≠ d D.v → 0 ≠ d D.r → 0 ≠ d D.w → d (t.partner q) = d (s.partner q) := by
    intro hu hv hr hw
    exact congrArg d (D.rest q (hout q (by rwa [dq]) (by rwa [dq]) (by rwa [dq]) (by rwa [dq]))).symm
  have hcw (a b c e : Fin (2*N)) :
      crossWeight (d a,d b) (d c,d e) = crossWeight (a.val,b.val) (c.val,e.val) := by
    simp only [crossWeight,d,raw_crosses_step q.isLt a.isLt b.isLt c.isLt e.isLt]
  have hbalance : d i ≠ d D.u → d i ≠ d D.v → d i ≠ d D.r → d i ≠ d D.w →
      crossWeight (d D.u,d D.r) (d i,d (s.partner i)) + crossWeight (d D.v,d D.w) (d i,d (s.partner i)) =
        crossWeight (d D.u,d D.v) (d i,d (s.partner i)) + crossWeight (d D.r,d D.w) (d i,d (s.partner i)) := by
    intro hu hv hr hw
    have hiout := hout i hu hv hr hw
    simp only [hcw,D.rest i hiout]
    exact D.balance i hiout
  have hgain (len : ℕ) (hb : d (s.partner q) < len) (ha : len ≤ d (s.partner i)) :
      meetWeight (cycInterval N q.val len) (D.u.val,D.v.val) + meetWeight (cycInterval N q.val len) (D.r.val,D.w.val) <
        meetWeight (cycInterval N q.val len) (D.u.val,D.r.val) + meetWeight (cycInterval N q.val len) (D.v.val,D.w.val) := by
    have hlen : len < 2*N+1 := by have := dbound (s.partner i); omega
    have hineq := hI.2 q ⟨len,hlen⟩
    change (fPivotQ s i ∩ cycInterval N q.val len).card ≤ cyclicRank t (cycInterval N q.val len) at hineq
    have hex := pivotQ_interval_excess s i hs len hb ha
    change (fPivotQ s i ∩ cycInterval N q.val len).card = cyclicRank s (cycInterval N q.val len) + 1 at hex
    have heq := D.rank_equation (cycInterval N q.val len)
    omega
  have hg1 := hgain (d (s.partner q)+1) (by omega) (by omega)
  have hg2 := hgain (d (s.partner i)) hba (by omega)
  simp only [meetWeight_interval,meetBit,Nat.lt_succ_iff] at hg1 hg2
  exact two_interval_gain_impossible (d i) (d (s.partner i)) (d (s.partner q))
    (d (t.partner i)) (d (t.partner q)) (d D.u) (d D.v) (d D.r) (d D.w)
    hba hap hBA (dle _) (dle _) (dle _) (dle _) hpa hqb hpA hqB hqout hbalance hg1 hg2

end OG
#print axioms OG.bc_nonbasis
