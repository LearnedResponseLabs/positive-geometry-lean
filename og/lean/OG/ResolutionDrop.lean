/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ChordCount
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L1

/-- The spectator calculation quantifies over arbitrary endpoint positions. -/
theorem spectator_resolution (x y z w a b : ℕ)
    (hxy : x < y) (hyz : y < z) (hzw : z < w) (hab : a < b)
    (ha : a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ a ≠ w)
    (hb : b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ b ≠ w) :
    crossWeight (x,z) (a,b) + crossWeight (y,w) (a,b) =
      crossWeight (x,y) (a,b) + crossWeight (z,w) (a,b) +
        2 * bridgeWeight x y z w (a,b) := by
  simp only [crossWeight, Raw.crosses, min_eq_left hxy.le, max_eq_right hxy.le,
    min_eq_left hyz.le, max_eq_right hyz.le, min_eq_left hzw.le, max_eq_right hzw.le,
    min_eq_left (hxy.trans hyz).le, max_eq_right (hxy.trans hyz).le,
    min_eq_left (hyz.trans hzw).le, max_eq_right (hyz.trans hzw).le,
    min_eq_left hab.le, max_eq_right hab.le,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bridgeWeight]
  split_ifs <;> omega

end OG.L1

namespace OG
open L1

theorem resolution_drop {N : ℕ} (s t : Matching N) (x y z w : Fin (2*N))
    (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (htx : t.partner x = z) (hty : t.partner y = w)
    (hsx : s.partner x = y) (hsz : s.partner z = w)
    (hrest : ∀ v, v ∉ ({x,y,z,w} : Finset (Fin (2*N))) → s.partner v = t.partner v) :
    xing t - xing s = 1 + 2 * joins t (arc y z) (arc w x) := by
  let F : Finset (Fin (2*N)) := {x,y,z,w}
  let C := outsideChords t F
  have htz : t.partner z = x := by rw [← htx, t.involutive]
  have htw : t.partner w = y := by rw [← hty, t.involutive]
  have hF : ∀ v ∈ F, t.partner v ∈ F := by
    intro v hv
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [F,htx,hty,htz,htw]
  have hsame : outsideChords s F = C := outsideChords_eq s t F hrest
  have hT : chordSet t = insert (x.val,z.val) (insert (y.val,w.val) C) := by
    have h := chordSet_split t x z y w (hxy.trans hyz) (hyz.trans hzw) htx hty
    simpa only [C,F,Finset.insert_comm z y] using h
  have hS : chordSet s = insert (x.val,y.val) (insert (z.val,w.val) C) := by
    rw [chordSet_split s x y z w hxy hzw hsx hsz]
    rw [show ({x,y,z,w} : Finset _) = F from rfl, hsame]
  have hxn (v : ℕ) : (x.val,v) ∉ C := outsideChords_notMem t F x v (by simp [F])
  have hyn (v : ℕ) : (y.val,v) ∉ C := outsideChords_notMem t F y v (by simp [F])
  have hzn (v : ℕ) : (z.val,v) ∉ C := outsideChords_notMem t F z v (by simp [F])
  have hxyv : x.val < y.val := hxy
  have hyzv : y.val < z.val := hyz
  have hzwv : z.val < w.val := hzw
  have hsum : (∑ c ∈ C, (crossWeight (x.val,z.val) c + crossWeight (y.val,w.val) c)) =
      (∑ c ∈ C, (crossWeight (x.val,y.val) c + crossWeight (z.val,w.val) c)) +
        2 * ∑ c ∈ C, bridgeWeight x.val y.val z.val w.val c := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    obtain ⟨i,rfl,hi,hip⟩ := (mem_outsideChords t F c).mp hc
    have hp : t.partner i ∉ F := by
      intro hp
      have h := hF (t.partner i) hp
      rw [t.involutive] at h
      exact hi h
    have hi' : i.val ≠ x.val ∧ i.val ≠ y.val ∧ i.val ≠ z.val ∧ i.val ≠ w.val := by
      simpa only [F, Finset.mem_insert, Finset.mem_singleton, not_or, ne_eq, Fin.val_inj] using hi
    have hp' : (t.partner i).val ≠ x.val ∧ (t.partner i).val ≠ y.val ∧
        (t.partner i).val ≠ z.val ∧ (t.partner i).val ≠ w.val := by
      simpa only [F, Finset.mem_insert, Finset.mem_singleton, not_or, ne_eq, Fin.val_inj] using hp
    exact spectator_resolution _ _ _ _ _ _ hxyv hyzv hzwv hip hi' hp'
  have hj : joins t (arc y z) (arc w x) =
      ∑ c ∈ C, bridgeWeight x.val y.val z.val w.val c := by
    rw [joins_sum, hT, Finset.sum_insert (by simp [hxn, hxyv.ne]), Finset.sum_insert (hyn _)]
    rw [joinWeight_arcs x y z w x z hyz (hxy.trans (hyz.trans hzw)),
      joinWeight_arcs x y z w y w hyz (hxy.trans (hyz.trans hzw))]
    have hzero : bridgeWeight x.val y.val z.val w.val (x.val,z.val) = 0 ∧
        bridgeWeight x.val y.val z.val w.val (y.val,w.val) = 0 := by
      simp only [bridgeWeight]
      constructor <;> split_ifs <;> omega
    rw [hzero.1,hzero.2,zero_add,zero_add]
    apply Finset.sum_congr rfl
    intro c hc
    obtain ⟨i,rfl,_,_⟩ := (mem_outsideChords t F c).mp hc
    exact joinWeight_arcs x y z w i (t.partner i) hyz (hxy.trans (hyz.trans hzw))
  have htcount := xing_double t
  have hscount := xing_double s
  rw [hT, doubleCross_pair C _ _ (hxn _) (hyn _) (by intro h; have := congrArg Prod.fst h; omega)] at htcount
  rw [hS, doubleCross_pair C _ _ (hxn _) (hzn _) (by intro h; have := congrArg Prod.fst h; omega)] at hscount
  have hpairT : crossWeight (x.val,z.val) (y.val,w.val) = 1 := by
    simp only [crossWeight,Raw.crosses,min_eq_left (hxyv.trans hyzv).le,
      max_eq_right (hxyv.trans hyzv).le,min_eq_left (hyzv.trans hzwv).le,
      max_eq_right (hyzv.trans hzwv).le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> omega
  have hpairS : crossWeight (x.val,y.val) (z.val,w.val) = 0 := by
    simp only [crossWeight,Raw.crosses,min_eq_left hxyv.le,max_eq_right hxyv.le,
      min_eq_left hzwv.le,max_eq_right hzwv.le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> omega
  rw [hpairT] at htcount
  rw [hpairS] at hscount
  rw [hj]
  omega

end OG
#print axioms OG.resolution_drop
