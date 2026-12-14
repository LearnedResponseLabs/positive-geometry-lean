/- SPDX-License-Identifier: Apache-2.0 -/
import OG.PivotBits
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem pivotP_mem {N : ℕ} (t : Matching N) (i v : Fin (2*N)) :
    v ∈ fPivotP t i ↔ v = t.partner (next i) ∨ v ≠ next i ∧ before i v (t.partner v) := by
  rw [pivotP_eq]
  simp only [Finset.mem_insert,Finset.mem_erase,necklace,Finset.mem_filter,Finset.mem_univ,true_and,before]

theorem CoverPair.pivots_outside {N : ℕ} {s t : Matching N} (D : CoverPair s t)
    (i v : Fin (2*N)) (hv : v ∉ ({D.u,D.v,D.r,D.w} : Finset _)) :
    v ∈ fPivotP t i ↔ v ∈ fPivotP s i := by
  have hinv (M : Matching N) : v = M.partner (next i) ↔ M.partner v = next i := by
    constructor
    · rintro rfl; exact M.involutive _
    · intro h; simpa only [M.involutive v] using congrArg M.partner h
  rw [pivotP_mem,pivotP_mem,hinv t,hinv s,D.rest v hv]

theorem CoverPair.pivots_difference {N : ℕ} {s t : Matching N} (D : CoverPair s t)
    (i : Fin (2*N)) (hs : liftable s i) (ht : liftable t i) :
    (∀ x ∈ fPivotP t i, x ∉ fPivotP s i → ∀ y ∈ fPivotP t i, y ∉ fPivotP s i → x = y) ∧
    (∀ x ∈ fPivotP t i, x ∉ fPivotP s i → ∀ y ∈ fPivotP s i, y ∉ fPivotP t i →
      before i (t.partner (next i)) x ∨ before i y (t.partner i)) := by
  let d : Fin (2*N) → ℕ := fun v => Raw.step (2*N) i.val v.val
  have dinj : Function.Injective d := by
    intro a b he
    apply Fin.ext
    dsimp only [d] at he
    rw [step_formula i.isLt a.isLt,step_formula i.isLt b.isLt] at he
    have ha := a.isLt; have hb := b.isLt; have hi := i.isLt
    split_ifs at he <;> omega
  have dp : d i = 0 := by simp [d,Raw.step]
  have dq : d (next i) = 1 := by
    dsimp only [d]
    rw [step_formula i.isLt (next i).isLt]
    have hv := next_val i
    have hi := i.isLt
    split_ifs at * <;> omega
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
  have hpA := And.intro (hiff t D.u D.r i D.tu)
    (And.intro (hiff t D.v D.w i D.tv) (And.intro (hiff t D.r D.u i htr) (hiff t D.w D.v i htw)))
  have hqb := And.intro (hiff s D.u D.v (next i) D.su)
    (And.intro (hiff s D.v D.u (next i) hsv) (And.intro (hiff s D.r D.w (next i) D.sr) (hiff s D.w D.r (next i) hsw)))
  have hqB := And.intro (hiff t D.u D.r (next i) D.tu)
    (And.intro (hiff t D.v D.w (next i) D.tv) (And.intro (hiff t D.r D.u (next i) htr) (hiff t D.w D.v (next i) htw)))
  rw [dp] at hpa hpA
  rw [dq] at hqb hqB
  have hoS := liftable_order s i hs
  have hoT := liftable_order t i ht
  change d (next i) < d (s.partner (next i)) ∧ d (s.partner (next i)) < d (s.partner i) at hoS
  change d (next i) < d (t.partner (next i)) ∧ d (t.partner (next i)) < d (t.partner i) at hoT
  rw [dq] at hoS hoT
  have hcross : Raw.crosses (d D.u,d D.r) (d D.v,d D.w) = true := by
    rw [raw_crosses_step i.isLt D.u.isLt D.r.isLt D.v.isLt D.w.isLt]
    exact D.upper_cross
  have hout (v : Fin (2*N)) (hu : d v ≠ d D.u) (hv : d v ≠ d D.v)
      (hr : d v ≠ d D.r) (hw : d v ≠ d D.w) : v ∉ ({D.u,D.v,D.r,D.w} : Finset _) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun h => hu (congrArg d h),fun h => hv (congrArg d h),fun h => hr (congrArg d h),fun h => hw (congrArg d h)⟩
  have hqout : 1 ≠ d D.u → 1 ≠ d D.v → 1 ≠ d D.r → 1 ≠ d D.w → d (t.partner (next i)) = d (s.partner (next i)) := by
    intro hu hv hr hw
    exact congrArg d (D.rest (next i) (hout (next i) (by rwa [dq]) (by rwa [dq]) (by rwa [dq]) (by rwa [dq]))).symm
  have hpout : 0 ≠ d D.u → 0 ≠ d D.v → 0 ≠ d D.r → 0 ≠ d D.w → d (t.partner i) = d (s.partner i) := by
    intro hu hv hr hw
    exact congrArg d (D.rest i (hout i (by rwa [dp]) (by rwa [dp]) (by rwa [dp]) (by rwa [dp]))).symm
  have hbalance : 0 ≠ d D.u → 0 ≠ d D.v → 0 ≠ d D.r → 0 ≠ d D.w →
      crossWeight (d D.u,d D.r) (0,d (t.partner i)) + crossWeight (d D.v,d D.w) (0,d (t.partner i)) =
        crossWeight (d D.u,d D.v) (0,d (t.partner i)) + crossWeight (d D.r,d D.w) (0,d (t.partner i)) := by
    intro hu hv hr hw
    have hiout := hout i (by rwa [dp]) (by rwa [dp]) (by rwa [dp]) (by rwa [dp])
    have hcw (a b c e : Fin (2*N)) :
        crossWeight (d a,d b) (d c,d e) = crossWeight (a.val,b.val) (c.val,e.val) := by
      simp only [crossWeight,d,raw_crosses_step i.isLt a.isLt b.isLt c.isLt e.isLt]
    rw [← dp]
    simp only [hcw]
    exact D.balance i hiout
  have hF (x) (hxt : x ∈ fPivotP t i) (hxs : x ∉ fPivotP s i) : x ∈ ({D.u,D.v,D.r,D.w} : Finset _) := by
    by_contra hn
    exact hxs ((D.pivots_outside i x hn).mp hxt)
  have hF' (x) (hxs : x ∈ fPivotP s i) (hxt : x ∉ fPivotP t i) : x ∈ ({D.u,D.v,D.r,D.w} : Finset _) := by
    by_contra hn
    exact hxt ((D.pivots_outside i x hn).mpr hxs)
  have hmemT (x) (hx : x ∈ ({D.u,D.v,D.r,D.w} : Finset _)) :
      x ∈ fPivotP t i ↔ upperBit (d D.u) (d D.v) (d D.r) (d D.w) (d (t.partner (next i))) (d x) := by
    rw [pivotP_mem]
    unfold upperBit
    rw [show d x ≠ 1 ↔ x ≠ next i by rw [← dq]; exact not_congr dinj.eq_iff]
    simp only [dinj.eq_iff]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    all_goals simp only [D.tu,D.tv,htr,htw,before,d,D.huv,D.hur,D.huw,D.hvr,D.hvw,D.hrw,
      Ne.symm D.huv,Ne.symm D.hur,Ne.symm D.huw,Ne.symm D.hvr,Ne.symm D.hvw,Ne.symm D.hrw,or_false,false_or,true_and,and_false,false_and,eq_self_iff_true]
  have hmemS (x) (hx : x ∈ ({D.u,D.v,D.r,D.w} : Finset _)) :
      x ∈ fPivotP s i ↔ lowerBit (d D.u) (d D.v) (d D.r) (d D.w) (d (s.partner (next i))) (d x) := by
    rw [pivotP_mem]
    unfold lowerBit
    rw [show d x ≠ 1 ↔ x ≠ next i by rw [← dq]; exact not_congr dinj.eq_iff]
    simp only [dinj.eq_iff]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    all_goals simp only [D.su,D.sr,hsv,hsw,before,d,D.huv,D.hur,D.huw,D.hvr,D.hvw,D.hrw,
      Ne.symm D.huv,Ne.symm D.hur,Ne.symm D.huw,Ne.symm D.hvr,Ne.symm D.hvw,Ne.symm D.hrw,or_false,false_or,true_and,and_false,false_and,eq_self_iff_true]
  have htag (x) (hx : x ∈ ({D.u,D.v,D.r,D.w} : Finset _)) :
      d x = d D.u ∨ d x = d D.v ∨ d x = d D.r ∨ d x = d D.w := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,dinj.eq_iff] using hx
  constructor
  · intro x hxt hxs y hyt hys
    have hx := hF x hxt hxs
    have hy := hF y hyt hys
    apply dinj
    exact upper_difference_unique (d D.u) (d D.v) (d D.r) (d D.w) (d (s.partner (next i))) (d (t.partner (next i)))
      (fun h => D.huv (dinj h)) (fun h => D.hur (dinj h)) (fun h => D.huw (dinj h))
      (fun h => D.hvr (dinj h)) (fun h => D.hvw (dinj h)) (fun h => D.hrw (dinj h))
      hcross hoS.1 hoT.1 hqb hqB hqout (d x) (d y) (htag x hx) (htag y hy)
      ((hmemT x hx).mp hxt) (fun h => hxs ((hmemS x hx).mpr h))
      ((hmemT y hy).mp hyt) (fun h => hys ((hmemS y hy).mpr h))
  · intro x hxt hxs y hys hyt
    have hx := hF x hxt hxs
    have hy := hF' y hys hyt
    exact pivot_difference_order (d D.u) (d D.v) (d D.r) (d D.w)
      (d (s.partner i)) (d (s.partner (next i))) (d (t.partner i)) (d (t.partner (next i)))
      (fun h => D.huv (dinj h)) (fun h => D.hur (dinj h)) (fun h => D.huw (dinj h))
      (fun h => D.hvr (dinj h)) (fun h => D.hvw (dinj h)) (fun h => D.hrw (dinj h))
      hcross hoS.1 hoS.2 hoT.1 hoT.2 hpa hpA hqb hqB hqout hpout hbalance
      (d x) (d y) (htag x hx) (htag y hy)
      ((hmemT x hx).mp hxt) (fun h => hxs ((hmemS x hx).mpr h))
      (fun h => hyt ((hmemT y hy).mpr h)) ((hmemS y hy).mp hys)

end OG.L1
