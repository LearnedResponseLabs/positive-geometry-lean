/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ExchangeTrichotomy
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem encode_rewire {N : ℕ} (s t : Matching N) (a b c d : Fin (2*N))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hsab : s.partner a = b) (hscd : s.partner c = d)
    (hrest : ∀ v, v ∉ ({a,b,c,d} : Finset (Fin (2*N))) → s.partner v = t.partner v) :
    s.encode = Raw.setPair (Raw.setPair t.encode a.val b.val) c.val d.val := by
  have hsba : s.partner b = a := by rw [← hsab,s.involutive]
  have hsdc : s.partner d = c := by rw [← hscd,s.involutive]
  apply List.ext_getElem
  · simp [Raw.setPair]
  · intro n hn hn'
    let v : Fin (2*N) := ⟨n, by simpa only [encode_length] using hn⟩
    have hn0 : n < t.encode.length := by simpa only [encode_length] using hn
    rw [← List.getD_eq_getElem s.encode 0 hn]
    simp only [Raw.setPair,List.getElem_set]
    rw [← List.getD_eq_getElem t.encode 0 hn0]
    change (s.encode.getD v.val 0) = _
    rw [encode_get s v]
    change _ = if d.val = v.val then c.val else if c.val = v.val then d.val else
      if b.val = v.val then a.val else if a.val = v.val then b.val else t.encode.getD v.val 0
    rw [encode_get t v]
    simp only [Fin.val_inj]
    by_cases hvd : v = d
    · rw [hvd]; simp [hsdc]
    by_cases hvc : v = c
    · rw [hvc]; simp [hscd,ne_eq,Fin.val_inj,hcd.symm]
    by_cases hvb : v = b
    · rw [hvb]; simp [hsba,ne_eq,Fin.val_inj,hbd.symm,hbc.symm]
    by_cases hva : v = a
    · rw [hva]; simp [hsab,ne_eq,Fin.val_inj,had.symm,hac.symm,hab.symm]
    have he := hrest v (by simp [hva,hvb,hvc,hvd])
    simp [Ne.symm hvd,Ne.symm hvc,Ne.symm hvb,Ne.symm hva,he]

theorem resolves_of_ordered {N : ℕ} (s t : Matching N) (a b c d : Fin (2*N))
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hta : t.partner a = c) (htb : t.partner b = d)
    (hs : (s.partner a = b ∧ s.partner c = d) ∨ (s.partner a = d ∧ s.partner b = c))
    (hrest : ∀ v, v ∉ ({a,b,c,d} : Finset (Fin (2*N))) → s.partner v = t.partner v) :
    Resolves s t := by
  have hca : (a.val,c.val) ∈ Raw.chords t.encode := by
    apply List.mem_toFinset.mp
    exact (mem_chordSet t _).mpr ⟨a,by rw [hta],by rw [hta]; exact hab.trans hbc⟩
  have hcb : (b.val,d.val) ∈ Raw.chords t.encode := by
    apply List.mem_toFinset.mp
    exact (mem_chordSet t _).mpr ⟨b,by rw [htb],by rw [htb]; exact hbc.trans hcd⟩
  have hcross : Raw.crosses (a.val,c.val) (b.val,d.val) = true := by
    have habv : a.val < b.val := hab
    have hbcv : b.val < c.val := hbc
    have hcdv : c.val < d.val := hcd
    simp only [Raw.crosses,min_eq_left (habv.trans hbcv).le,max_eq_right (habv.trans hbcv).le,
      min_eq_left (hbcv.trans hcdv).le,max_eq_right (hbcv.trans hcdv).le,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact Or.inl ⟨⟨habv,hbcv⟩,hcdv⟩
  unfold Resolves Raw.resolutions
  rw [List.mem_dedup]
  apply List.mem_flatMap.mpr
  refine ⟨(a.val,c.val),hca,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(b.val,d.val),by simp [hcb,hab,hcross],?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases hs with hs | hs
  · exact Or.inl (encode_rewire s t a b c d hab.ne (hab.trans hbc).ne (hab.trans (hbc.trans hcd)).ne
      hbc.ne (hbc.trans hcd).ne hcd.ne hs.1 hs.2 hrest)
  · apply Or.inr
    apply encode_rewire s t a d b c (hab.trans (hbc.trans hcd)).ne hab.ne (hab.trans hbc).ne
      (hbc.trans hcd).ne.symm hcd.ne.symm hbc.ne hs.1 hs.2
    intro v hv
    exact hrest v (by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or,and_assoc,and_left_comm,and_comm] using hv)

theorem resolves_exchange_stateB {N : ℕ} (t : Matching N) (i : Fin (2*N))
    (hi : stateB t i) : Resolves (exchange t i) t := by
  have ho := (stateB_iff_order t i).mp hi
  have hp : t.partner i ≠ next i := by
    intro h; rw [h] at ho; unfold before at ho; omega
  have he1 := exchange_self t i hp
  have he2 := exchange_next t i hp
  have he3 : (exchange t i).partner (t.partner i) = next i := by
    rw [← he2,(exchange t i).involutive]
  have he4 : (exchange t i).partner (t.partner (next i)) = i := by
    rw [← he1,(exchange t i).involutive]
  let F : Finset (Fin (2*N)) := {i,next i,t.partner i,t.partner (next i)}
  have hrest (v) (hv : v ∉ F) : (exchange t i).partner v = t.partner v := by
    have hn : v ≠ i ∧ v ≠ next i ∧ v ≠ t.partner i ∧ v ≠ t.partner (next i) := by
      simpa only [F,Finset.mem_insert,Finset.mem_singleton,not_or] using hv
    apply exchange_other t i v hn.1 hn.2.1
    · intro h; exact hn.2.2.1 (by simpa only [t.involutive v] using congrArg t.partner h)
    · intro h; exact hn.2.2.2 (by simpa only [t.involutive v] using congrArg t.partner h)
  have hcases :
      (i < next i ∧ next i < t.partner i ∧ t.partner i < t.partner (next i)) ∨
      (t.partner i < t.partner (next i) ∧ t.partner (next i) < i ∧ i < next i) ∨
      (t.partner (next i) < i ∧ i < next i ∧ next i < t.partner i) ∨
      (next i < t.partner i ∧ t.partner i < t.partner (next i) ∧ t.partner (next i) < i) := by
    have hi' := i.isLt; have hq := (next i).isLt
    have ha := (t.partner i).isLt; have hb := (t.partner (next i)).isLt
    unfold before at ho
    rw [step_formula i.isLt (next i).isLt,step_formula i.isLt (t.partner i).isLt,
      step_formula i.isLt (t.partner (next i)).isLt] at ho
    have hv := next_val i
    simp only [Fin.lt_def]
    split_ifs at * <;> omega
  rcases hcases with h | h | h | h
  · exact resolves_of_ordered (exchange t i) t i (next i) (t.partner i) (t.partner (next i))
      h.1 h.2.1 h.2.2 rfl rfl (Or.inr ⟨he1,he2⟩) hrest
  · apply resolves_of_ordered (exchange t i) t (t.partner i) (t.partner (next i)) i (next i)
      h.1 h.2.1 h.2.2 (t.involutive i) (t.involutive (next i)) (Or.inr ⟨he3,he4⟩)
    intro v hv; apply hrest v
    simpa only [F,Finset.mem_insert,Finset.mem_singleton,not_or,and_assoc,and_comm,and_left_comm] using hv
  · apply resolves_of_ordered (exchange t i) t (t.partner (next i)) i (next i) (t.partner i)
      h.1 h.2.1 h.2.2 (t.involutive (next i)) rfl (Or.inl ⟨he4,he2⟩)
    intro v hv; apply hrest v
    simpa only [F,Finset.mem_insert,Finset.mem_singleton,not_or,and_assoc,and_comm,and_left_comm] using hv
  · apply resolves_of_ordered (exchange t i) t (next i) (t.partner i) (t.partner (next i)) i
      h.1 h.2.1 h.2.2 rfl (t.involutive i) (Or.inl ⟨he2,he4⟩)
    intro v hv; apply hrest v
    simpa only [F,Finset.mem_insert,Finset.mem_singleton,not_or,and_assoc,and_comm,and_left_comm] using hv

end OG.L1
