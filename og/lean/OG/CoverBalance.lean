/- SPDX-License-Identifier: Apache-2.0 -/
import OG.CoverStructure
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L1

theorem two_pair_balance {N : ℕ} (s t : Matching N) (C : Finset (ℕ × ℕ))
    (a b c d : ℕ × ℕ) (hT : chordSet t = insert a (insert b C))
    (hS : chordSet s = insert c (insert d C))
    (ha : a ∉ C) (hb : b ∉ C) (hc : c ∉ C) (hd : d ∉ C) (hab : a ≠ b) (hcd : c ≠ d)
    (hcross : crossWeight a b = 1) (hnoncross : crossWeight c d = 0)
    (hcount : xing s + 1 = xing t)
    (hmono : ∀ e ∈ C, crossWeight c e + crossWeight d e ≤ crossWeight a e + crossWeight b e) :
    ∀ e ∈ C, crossWeight a e + crossWeight b e = crossWeight c e + crossWeight d e := by
  have ht := xing_double t
  have hs := xing_double s
  rw [hT,doubleCross_pair C a b ha hb hab,hcross] at ht
  rw [hS,doubleCross_pair C c d hc hd hcd,hnoncross] at hs
  have hsum : (∑ e ∈ C, (crossWeight c e + crossWeight d e)) =
      ∑ e ∈ C, (crossWeight a e + crossWeight b e) := by omega
  intro e he
  exact ((Finset.sum_eq_sum_iff_of_le hmono).mp hsum e he).symm

theorem spectator_nested_le (x y z w a b : ℕ)
    (hxy : x < y) (hyz : y < z) (hzw : z < w) (hab : a < b)
    (ha : a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ a ≠ w)
    (hb : b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ b ≠ w) :
    crossWeight (x,w) (a,b) + crossWeight (y,z) (a,b) ≤
      crossWeight (x,z) (a,b) + crossWeight (y,w) (a,b) := by
  simp only [crossWeight,Raw.crosses,
    min_eq_left (hxy.trans (hyz.trans hzw)).le,max_eq_right (hxy.trans (hyz.trans hzw)).le,
    min_eq_left hyz.le,max_eq_right hyz.le,
    min_eq_left (hxy.trans hyz).le,max_eq_right (hxy.trans hyz).le,
    min_eq_left (hyz.trans hzw).le,max_eq_right (hyz.trans hzw).le,
    min_eq_left hab.le,max_eq_right hab.le,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> omega

theorem cover_spectator_balance {N : ℕ} (s t : Matching N) (x y z w : Fin (2*N))
    (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (htx : t.partner x = z) (hty : t.partner y = w)
    (hs : (s.partner x = y ∧ s.partner z = w) ∨ (s.partner x = w ∧ s.partner y = z))
    (hrest : ∀ v, v ∉ ({x,y,z,w} : Finset (Fin (2*N))) → s.partner v = t.partner v)
    (hcount : xing s + 1 = xing t) :
    ∀ c ∈ outsideChords t {x,y,z,w},
      crossWeight (x.val,z.val) c + crossWeight (y.val,w.val) c =
        if s.partner x = y then crossWeight (x.val,y.val) c + crossWeight (z.val,w.val) c
        else crossWeight (x.val,w.val) c + crossWeight (y.val,z.val) c := by
  let F : Finset (Fin (2*N)) := {x,y,z,w}
  let C := outsideChords t F
  have htz : t.partner z = x := by rw [← htx,t.involutive]
  have htw : t.partner w = y := by rw [← hty,t.involutive]
  have hF : ∀ v ∈ F, t.partner v ∈ F := by
    intro v hv
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [F,htx,hty,htz,htw]
  have hsame : outsideChords s F = C := outsideChords_eq s t F hrest
  have hT : chordSet t = insert (x.val,z.val) (insert (y.val,w.val) C) := by
    have h := chordSet_split t x z y w (hxy.trans hyz) (hyz.trans hzw) htx hty
    simpa only [C,F,Finset.insert_comm z y] using h
  have hn (v : Fin (2*N)) (hv : v ∈ F) (r : ℕ) : (v.val,r) ∉ C := outsideChords_notMem t F v r hv
  have hxyv : x.val < y.val := hxy
  have hyzv : y.val < z.val := hyz
  have hzwv : z.val < w.val := hzw
  have hdata (c) (hc : c ∈ C) : c.1 < c.2 ∧
      (c.1 ≠ x.val ∧ c.1 ≠ y.val ∧ c.1 ≠ z.val ∧ c.1 ≠ w.val) ∧
      (c.2 ≠ x.val ∧ c.2 ≠ y.val ∧ c.2 ≠ z.val ∧ c.2 ≠ w.val) := by
    obtain ⟨i,rfl,hi,hip⟩ := (mem_outsideChords t F c).mp hc
    have hp : t.partner i ∉ F := by intro hp; have := hF _ hp; rw [t.involutive] at this; exact hi this
    refine ⟨hip,?_,?_⟩
    · simpa only [F,Finset.mem_insert,Finset.mem_singleton,not_or,ne_eq,Fin.val_inj] using hi
    · simpa only [F,Finset.mem_insert,Finset.mem_singleton,not_or,ne_eq,Fin.val_inj] using hp
  have hcross : crossWeight (x.val,z.val) (y.val,w.val) = 1 := by
    simp only [crossWeight,Raw.crosses,min_eq_left (hxyv.trans hyzv).le,
      max_eq_right (hxyv.trans hyzv).le,min_eq_left (hyzv.trans hzwv).le,
      max_eq_right (hyzv.trans hzwv).le,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    split_ifs <;> omega
  have hab : (x.val,z.val) ≠ (y.val,w.val) := by intro h; have := congrArg Prod.fst h; omega
  rcases hs with hs | hs
  · have hS : chordSet s = insert (x.val,y.val) (insert (z.val,w.val) C) := by
      rw [chordSet_split s x y z w hxy hzw hs.1 hs.2]
      rw [show ({x,y,z,w} : Finset _) = F from rfl,hsame]
    have hnoncross : crossWeight (x.val,y.val) (z.val,w.val) = 0 := by
      simp only [crossWeight,Raw.crosses,min_eq_left hxyv.le,max_eq_right hxyv.le,
        min_eq_left hzwv.le,max_eq_right hzwv.le,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      split_ifs <;> omega
    have hbal := two_pair_balance s t C _ _ _ _ hT hS
      (hn x (by simp [F]) _) (hn y (by simp [F]) _) (hn x (by simp [F]) _) (hn z (by simp [F]) _)
      hab (by intro h; have := congrArg Prod.fst h; omega) hcross hnoncross hcount (by
        intro c hc
        have hd := hdata c hc
        have he := spectator_resolution x.val y.val z.val w.val c.1 c.2 hxyv hyzv hzwv hd.1 hd.2.1 hd.2.2
        cases c; dsimp only at *; omega)
    intro c hc
    rw [hs.1,if_pos rfl]
    exact hbal c hc
  · have hS : chordSet s = insert (x.val,w.val) (insert (y.val,z.val) C) := by
      rw [chordSet_split s x w y z (hxy.trans (hyz.trans hzw)) hyz hs.1 hs.2]
      have he : ({x,w,y,z} : Finset (Fin (2*N))) = F := by
        ext v; simp only [F,Finset.mem_insert,Finset.mem_singleton]; tauto
      rw [he,hsame]
    have hnoncross : crossWeight (x.val,w.val) (y.val,z.val) = 0 := by
      simp only [crossWeight,Raw.crosses,min_eq_left (hxyv.trans (hyzv.trans hzwv)).le,
        max_eq_right (hxyv.trans (hyzv.trans hzwv)).le,min_eq_left hyzv.le,max_eq_right hyzv.le,
        Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      split_ifs <;> omega
    have hbal := two_pair_balance s t C _ _ _ _ hT hS
      (hn x (by simp [F]) _) (hn y (by simp [F]) _) (hn x (by simp [F]) _) (hn y (by simp [F]) _)
      hab (by intro h; have := congrArg Prod.fst h; omega) hcross hnoncross hcount (by
        intro c hc
        have hd := hdata c hc
        exact spectator_nested_le x.val y.val z.val w.val c.1 c.2 hxyv hyzv hzwv hd.1 hd.2.1 hd.2.2)
    simpa only [hs.1,if_neg (hyz.trans hzw).ne.symm] using hbal

end OG.L1
