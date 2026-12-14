/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ResolutionDrop
import OG.LoweringComponents
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L1

private theorem getD_set_in (l : List ℕ) (v a b : ℕ) (hv : v < l.length) :
    (l.set a b).getD v 0 = if a = v then b else l.getD v 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hv),List.getElem_set,List.getD_eq_getElem l 0 hv]

theorem partner_of_rewire {N : ℕ} (s t : Matching N) (a b c d : Fin (2*N))
    (he : s.encode = Raw.setPair (Raw.setPair t.encode a.val b.val) c.val d.val) (v : Fin (2*N)) :
    s.partner v = if v = d then c else if v = c then d else if v = b then a else if v = a then b else t.partner v := by
  have h := congrArg (fun l : List ℕ => l.getD v.val 0) he
  simp only [Raw.setPair] at h
  rw [getD_set_in _ _ _ _ (by simpa using v.isLt),
    getD_set_in _ _ _ _ (by simpa using v.isLt),
    getD_set_in _ _ _ _ (by simpa using v.isLt),
    getD_set_in _ _ _ _ (by simpa using v.isLt),encode_get,encode_get] at h
  simp only [Fin.val_inj] at h
  split_ifs <;> apply Fin.ext <;> simp_all [eq_comm]

theorem resolves_cases {N : ℕ} (s t : Matching N) (h : Resolves s t) :
    ∃ x y z w : Fin (2*N), x < y ∧ y < z ∧ z < w ∧
      t.partner x = z ∧ t.partner y = w ∧
      ((s.partner x = y ∧ s.partner z = w) ∨ (s.partner x = w ∧ s.partner y = z)) ∧
      (∀ v, v ∉ ({x,y,z,w} : Finset (Fin (2*N))) → s.partner v = t.partner v) := by
  unfold Resolves Raw.resolutions at h
  rw [List.mem_dedup] at h
  obtain ⟨c,hc,hd⟩ := List.mem_flatMap.mp h
  obtain ⟨d,hd,he⟩ := List.mem_flatMap.mp hd
  simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at hd
  obtain ⟨x,rfl,hxz⟩ := (mem_chordSet t c).mp (List.mem_toFinset.mpr hc)
  obtain ⟨y,rfl,hyw⟩ := (mem_chordSet t d).mp (List.mem_toFinset.mpr hd.1)
  have hxy : x < y := hd.2.1
  have hcr := hd.2.2
  let z := t.partner x
  let w := t.partner y
  have hyz : y < z := by
    simp only [Raw.crosses,min_eq_left (show x.val ≤ (t.partner x).val from hxz.le),
      max_eq_right (show x.val ≤ (t.partner x).val from hxz.le),
      min_eq_left (show y.val ≤ (t.partner y).val from hyw.le),
      max_eq_right (show y.val ≤ (t.partner y).val from hyw.le),
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hcr
    change y.val < (t.partner x).val
    have hxyv : x.val < y.val := hxy
    omega
  have hzw : z < w := by
    simp only [Raw.crosses,min_eq_left (show x.val ≤ (t.partner x).val from hxz.le),
      max_eq_right (show x.val ≤ (t.partner x).val from hxz.le),
      min_eq_left (show y.val ≤ (t.partner y).val from hyw.le),
      max_eq_right (show y.val ≤ (t.partner y).val from hyw.le),
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hcr
    change (t.partner x).val < (t.partner y).val
    have hxyv : x.val < y.val := hxy
    omega
  refine ⟨x,y,z,w,hxy,hyz,hzw,rfl,rfl,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with he | he
  · have hp := partner_of_rewire s t x y z w he
    constructor
    · apply Or.inl
      constructor
      · simp [hp,hxy.ne,(hxy.trans hyz).ne,(hxy.trans (hyz.trans hzw)).ne]
      · simp [hp,hzw.ne]
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
      simp [hp,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2]
  · have hp := partner_of_rewire s t x w y z he
    constructor
    · apply Or.inr
      constructor
      · simp [hp,hxy.ne,(hxy.trans hyz).ne,(hxy.trans (hyz.trans hzw)).ne]
      · simp [hp,hyz.ne]
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
      simp [hp,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2]

end OG.L1
