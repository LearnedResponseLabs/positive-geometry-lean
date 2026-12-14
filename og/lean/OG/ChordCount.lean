/- SPDX-License-Identifier: Apache-2.0
   Crossing counts as finite sums; all spectator chords remain quantified. -/
import OG.Necklace
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L1

def chordSet {N : ℕ} (t : Matching N) : Finset (ℕ × ℕ) := (Raw.chords t.encode).toFinset

def crossWeight (c d : ℕ × ℕ) : ℕ := if Raw.crosses c d then 1 else 0

def doubleCross (C : Finset (ℕ × ℕ)) : ℕ := ∑ c ∈ C, ∑ d ∈ C, crossWeight c d

theorem raw_cross_symm (c d : ℕ × ℕ) : Raw.crosses c d = Raw.crosses d c := by
  simp [Raw.crosses, Bool.or_comm]

theorem crossWeight_symm (c d : ℕ × ℕ) : crossWeight c d = crossWeight d c := by
  simp only [crossWeight, raw_cross_symm c d]

@[simp] theorem crossWeight_self (c : ℕ × ℕ) : crossWeight c c = 0 := by
  simp [crossWeight, Raw.crosses]

theorem crossWeight_split (c d : ℕ × ℕ) :
    crossWeight c d =
      (if c.1 < d.1 ∧ Raw.crosses c d = true then 1 else 0) +
      (if d.1 < c.1 ∧ Raw.crosses d c = true then 1 else 0) := by
  rw [raw_cross_symm d c]
  by_cases h : c.1 = d.1
  · have hn : Raw.crosses c d = false := by
      simp only [Raw.crosses, h, min_def, max_def]
      split_ifs <;> simp_all <;> omega
    simp [crossWeight, hn]
  · rcases lt_or_gt_of_ne h with h | h <;>
      simp [crossWeight, h, not_lt.mpr h.le]

theorem raw_chords_nodup (p : Raw.Partner) : (Raw.chords p).Nodup := by
  apply List.Nodup.map
  · intro a b h
    exact congrArg Prod.fst h
  · exact List.nodup_range.filter _

private theorem filter_length_sum {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [h, ih, Nat.add_comm]

theorem xing_double {N : ℕ} (t : Matching N) : 2 * xing t = doubleCross (chordSet t) := by
  have hx : xing t = ∑ c ∈ chordSet t, ∑ d ∈ chordSet t,
      if c.1 < d.1 ∧ Raw.crosses c d = true then 1 else 0 := by
    unfold xing Raw.xing
    rw [List.length_flatMap, ← List.sum_toFinset _ (raw_chords_nodup _)]
    apply Finset.sum_congr rfl
    intro c _
    rw [filter_length_sum, ← List.sum_toFinset _ (raw_chords_nodup _)]
    simp [chordSet]
  rw [hx]
  unfold doubleCross
  simp_rw [crossWeight_split, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun c d => if d.1 < c.1 ∧ Raw.crosses d c = true then 1 else 0)]
  omega

theorem mem_chordSet {N : ℕ} (t : Matching N) (c : ℕ × ℕ) :
    c ∈ chordSet t ↔ ∃ i : Fin (2*N), c = (i.val, (t.partner i).val) ∧ i < t.partner i := by
  simp only [chordSet, List.mem_toFinset, Raw.chords, List.mem_map,
    List.mem_filter, List.mem_range, decide_eq_true_eq, encode_length]
  constructor
  · rintro ⟨a, ⟨ha, hlt⟩, hc⟩
    let i : Fin (2*N) := ⟨a,ha⟩
    have hg := encode_get t i
    refine ⟨i, ?_, ?_⟩
    · simpa only [i, hg] using hc.symm
    · change a < (t.partner i).val
      simpa only [← hg] using hlt
  · rintro ⟨i, rfl, hi⟩
    exact ⟨i.val, ⟨i.isLt, by simpa only [encode_get, Fin.lt_def] using hi⟩, by simp only [encode_get]⟩

theorem doubleCross_insert (C : Finset (ℕ × ℕ)) (a : ℕ × ℕ) (ha : a ∉ C) :
    doubleCross (insert a C) = doubleCross C + 2 * ∑ c ∈ C, crossWeight a c := by
  unfold doubleCross
  rw [Finset.sum_insert ha]
  simp_rw [Finset.sum_insert ha]
  rw [crossWeight_self, zero_add, Finset.sum_add_distrib]
  have h : (∑ c ∈ C, crossWeight c a) = ∑ c ∈ C, crossWeight a c :=
    Finset.sum_congr rfl (fun c _ => crossWeight_symm c a)
  rw [h]
  omega

def outsideChords {N : ℕ} (t : Matching N) (F : Finset (Fin (2*N))) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun i => i ∉ F ∧ i < t.partner i).image fun i => (i.val, (t.partner i).val)

theorem mem_outsideChords {N : ℕ} (t : Matching N) (F : Finset (Fin (2*N))) (c : ℕ × ℕ) :
    c ∈ outsideChords t F ↔ ∃ i : Fin (2*N), c = (i.val, (t.partner i).val) ∧
      i ∉ F ∧ i < t.partner i := by
  simp only [outsideChords, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, rfl, hi⟩
  · rintro ⟨i, rfl, hi⟩; exact ⟨i, hi, rfl⟩

theorem outsideChords_eq {N : ℕ} (s t : Matching N) (F : Finset (Fin (2*N)))
    (h : ∀ i, i ∉ F → s.partner i = t.partner i) : outsideChords s F = outsideChords t F := by
  ext c
  simp only [mem_outsideChords]
  constructor <;> rintro ⟨i, rfl, hi, hlt⟩
  · exact ⟨i, by rw [h i hi], hi, by rwa [← h i hi]⟩
  · exact ⟨i, by rw [h i hi], hi, by rwa [h i hi]⟩

theorem outsideChords_notMem {N : ℕ} (t : Matching N) (F : Finset (Fin (2*N)))
    (x : Fin (2*N)) (y : ℕ) (hx : x ∈ F) : (x.val,y) ∉ outsideChords t F := by
  rintro hc
  obtain ⟨i, he, hi, _⟩ := (mem_outsideChords t F _).mp hc
  have heq : x = i := Fin.ext (congrArg Prod.fst he)
  subst i
  exact hi hx

theorem chordSet_split {N : ℕ} (t : Matching N) (x y z w : Fin (2*N))
    (hxy : x < y) (hzw : z < w)
    (htx : t.partner x = y) (htz : t.partner z = w) :
    chordSet t = insert (x.val,y.val) (insert (z.val,w.val) (outsideChords t {x,y,z,w})) := by
  have hty : t.partner y = x := by rw [← htx, t.involutive]
  have htw : t.partner w = z := by rw [← htz, t.involutive]
  ext c
  simp only [Finset.mem_insert, mem_chordSet, mem_outsideChords]
  constructor
  · rintro ⟨i, rfl, hi⟩
    by_cases hx : i = x
    · subst i; simp [htx]
    by_cases hy : i = y
    · subst i; rw [hty] at hi; exact False.elim (hxy.asymm hi)
    by_cases hz : i = z
    · subst i; simp [htz]
    by_cases hw : i = w
    · subst i; rw [htw] at hi; exact False.elim (hzw.asymm hi)
    exact Or.inr (Or.inr ⟨i, rfl, by simp [hx,hy,hz,hw], hi⟩)
  · rintro (rfl | rfl | ⟨i,rfl,_,hi⟩)
    · exact ⟨x, by rw [htx], by rwa [htx]⟩
    · exact ⟨z, by rw [htz], by rwa [htz]⟩
    · exact ⟨i,rfl,hi⟩

theorem chordSet_image {N : ℕ} (t : Matching N) :
    chordSet t = (Finset.univ.filter fun i => i < t.partner i).image
      (fun i => (i.val, (t.partner i).val)) := by
  ext c
  simp only [mem_chordSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,rfl,hi⟩; exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩; exact ⟨i,rfl,hi⟩

def joinWeight {N : ℕ} (U V : Finset (Fin (2*N))) (c : ℕ × ℕ) : ℕ :=
  if (c.1 ∈ U.image Fin.val ∧ c.2 ∈ V.image Fin.val) ∨
    (c.1 ∈ V.image Fin.val ∧ c.2 ∈ U.image Fin.val) then 1 else 0

theorem joins_sum {N : ℕ} (t : Matching N) (U V : Finset (Fin (2*N))) :
    joins t U V = ∑ c ∈ chordSet t, joinWeight U V c := by
  rw [chordSet_image, Finset.sum_image]
  · simp only [joinWeight, Finset.mem_image, Fin.val_inj, exists_eq_right]
    rw [← Finset.sum_filter]
    simp [joins, Finset.filter_filter, and_assoc]
  · intro a _ b _ h
    exact Fin.ext (congrArg Prod.fst h)

theorem mem_arc_lt {N : ℕ} (a b v : Fin (2*N)) (hab : a < b) :
    v ∈ arc a b ↔ a < v ∧ v < b := by
  simp only [arc, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [step_formula a.isLt v.isLt, step_formula a.isLt b.isLt]
  have ha := a.isLt; have hb := b.isLt; have hv := v.isLt
  simp only [Fin.lt_def] at *
  split_ifs <;> omega

theorem mem_arc_wrap {N : ℕ} (a b v : Fin (2*N)) (hab : b < a) :
    v ∈ arc a b ↔ a < v ∨ v < b := by
  simp only [arc, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [step_formula a.isLt v.isLt, step_formula a.isLt b.isLt]
  have ha := a.isLt; have hb := b.isLt; have hv := v.isLt
  simp only [Fin.lt_def] at *
  split_ifs <;> omega

def bridgeWeight (x y z w : ℕ) (c : ℕ × ℕ) : ℕ :=
  if (y < c.1 ∧ c.1 < z ∧ (w < c.2 ∨ c.2 < x)) ∨
    ((w < c.1 ∨ c.1 < x) ∧ y < c.2 ∧ c.2 < z) then 1 else 0

theorem joinWeight_arcs {N : ℕ} (x y z w a b : Fin (2*N))
    (hyz : y < z) (hxw : x < w) :
    joinWeight (arc y z) (arc w x) (a.val,b.val) =
      bridgeWeight x.val y.val z.val w.val (a.val,b.val) := by
  simp only [joinWeight, Finset.mem_image, Fin.val_inj, exists_eq_right,
    mem_arc_lt y z _ hyz, mem_arc_wrap w x _ hxw, bridgeWeight, Fin.lt_def]
  simp only [and_assoc]

theorem doubleCross_pair (C : Finset (ℕ × ℕ)) (a b : ℕ × ℕ)
    (ha : a ∉ C) (hb : b ∉ C) (hab : a ≠ b) :
    doubleCross (insert a (insert b C)) = doubleCross C +
      2 * (crossWeight a b + ∑ c ∈ C, (crossWeight a c + crossWeight b c)) := by
  rw [doubleCross_insert _ a (by simp [ha,hab]), doubleCross_insert C b hb,
    Finset.sum_insert hb, Finset.sum_add_distrib]
  ring

end OG.L1
