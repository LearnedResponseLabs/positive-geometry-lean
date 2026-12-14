/- SPDX-License-Identifier: Apache-2.0 -/
import OG.IntervalRanks
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L1

structure CoverPair {N : ℕ} (s t : Matching N) where
  u : Fin (2*N)
  v : Fin (2*N)
  r : Fin (2*N)
  w : Fin (2*N)
  huv : u ≠ v
  hur : u ≠ r
  huw : u ≠ w
  hvr : v ≠ r
  hvw : v ≠ w
  hrw : r ≠ w
  su : s.partner u = v
  sr : s.partner r = w
  tu : t.partner u = r
  tv : t.partner v = w
  upper_cross : crosses u r v w
  rest : ∀ a, a ∉ ({u,v,r,w} : Finset (Fin (2*N))) → s.partner a = t.partner a
  balance : ∀ a, a ∉ ({u,v,r,w} : Finset (Fin (2*N))) →
    crossWeight (u.val,r.val) (a.val,(t.partner a).val) + crossWeight (v.val,w.val) (a.val,(t.partner a).val) =
      crossWeight (u.val,v.val) (a.val,(t.partner a).val) + crossWeight (r.val,w.val) (a.val,(t.partner a).val)

theorem normChord_mem_outside {N : ℕ} (t : Matching N) (F : Finset (Fin (2*N)))
    (hF : ∀ a ∈ F, t.partner a ∈ F) (a : Fin (2*N)) (ha : a ∉ F) :
    normChord a (t.partner a) ∈ outsideChords t F := by
  have hpa : t.partner a ∉ F := by intro h; have := hF _ h; rw [t.involutive] at this; exact ha this
  rcases lt_or_gt_of_ne (t.noFixed a).symm with h | h
  · apply (mem_outsideChords t F _).mpr
    exact ⟨a,by simp [normChord,min_eq_left (show a.val ≤ (t.partner a).val from h.le),
      max_eq_right (show a.val ≤ (t.partner a).val from h.le)],ha,h⟩
  · apply (mem_outsideChords t F _).mpr
    refine ⟨t.partner a,?_,hpa,by rwa [t.involutive]⟩
    simp only [normChord,min_eq_right (show (t.partner a).val ≤ a.val from h.le),
      max_eq_left (show (t.partner a).val ≤ a.val from h.le),t.involutive a]

theorem coverPair_exists {N : ℕ} (s t : Matching N) (hst : Covers s t) : Nonempty (CoverPair s t) := by
  obtain ⟨x,y,z,w,hxy,hyz,hzw,htx,hty,hs,hr⟩ := resolves_cases s t hst.1
  let F : Finset (Fin (2*N)) := {x,y,z,w}
  have htz : t.partner z = x := by rw [← htx,t.involutive]
  have htw : t.partner w = y := by rw [← hty,t.involutive]
  have hF : ∀ a ∈ F, t.partner a ∈ F := by
    intro a ha
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha | ha <;> rw [ha] <;> simp [F,htx,hty,htz,htw]
  have hbal (a) (ha : a ∉ F) := cover_spectator_balance s t x y z w hxy hyz hzw htx hty hs hr hst.2
    (normChord a (t.partner a)) (normChord_mem_outside t F hF a ha)
  simp_rw [crossWeight_norm_right] at hbal
  rcases hs with hs | hs
  · refine ⟨⟨x,y,z,w,hxy.ne,(hxy.trans hyz).ne,(hxy.trans (hyz.trans hzw)).ne,
      hyz.ne,(hyz.trans hzw).ne,hzw.ne,hs.1,hs.2,htx,hty,?_,hr,?_⟩⟩
    · unfold crosses
      have hx : x.val < y.val := hxy
      have hy : y.val < z.val := hyz
      have hz : z.val < w.val := hzw
      simp only [Raw.crosses,min_def,max_def,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      split_ifs <;> omega
    · intro a ha
      have h := hbal a ha
      rw [hs.1,if_pos rfl] at h
      exact h
  · have hsy : s.partner z = y := by rw [← hs.2,s.involutive]
    have hrest : ∀ a, a ∉ ({x,w,z,y} : Finset (Fin (2*N))) → s.partner a = t.partner a := by
      intro a ha; apply hr a
      simpa only [Finset.mem_insert,Finset.mem_singleton,not_or,and_assoc,and_comm,and_left_comm] using ha
    refine ⟨⟨x,w,z,y,(hxy.trans (hyz.trans hzw)).ne,(hxy.trans hyz).ne,hxy.ne,
      hzw.ne.symm,(hyz.trans hzw).ne.symm,hyz.ne.symm,hs.1,hsy,htx,htw,?_,hrest,?_⟩⟩
    · unfold crosses
      have hx : x.val < y.val := hxy
      have hy : y.val < z.val := hyz
      have hz : z.val < w.val := hzw
      simp only [Raw.crosses,min_def,max_def,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      split_ifs <;> omega
    · intro a ha
      have haF : a ∉ F := by
        simpa only [F,Finset.mem_insert,Finset.mem_singleton,not_or,and_assoc,and_comm,and_left_comm] using ha
      have h := hbal a haF
      rw [hs.1,if_neg (hyz.trans hzw).ne.symm] at h
      rw [crossWeight_flip_left w.val y.val,crossWeight_flip_left z.val y.val]
      exact h

theorem meetWeight_norm {N : ℕ} (W : Finset (Fin (2*N))) (a b : Fin (2*N)) :
    meetWeight W (normChord a b) = meetWeight W (a.val,b.val) := by
  unfold normChord
  rcases le_total a.val b.val with h | h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h]
    simp only [meetWeight,or_comm]

theorem CoverPair.rank_equation {N : ℕ} {s t : Matching N} (D : CoverPair s t)
    (W : Finset (Fin (2*N))) :
    cyclicRank t W + (meetWeight W (D.u.val,D.v.val) + meetWeight W (D.r.val,D.w.val)) =
      cyclicRank s W + (meetWeight W (D.u.val,D.r.val) + meetWeight W (D.v.val,D.w.val)) := by
  let F : Finset (Fin (2*N)) := {D.u,D.v,D.r,D.w}
  let C := outsideChords t F
  have hT : chordSet t = insert (normChord D.u D.r) (insert (normChord D.v D.w) C) := by
    rw [chordSet_two t D.u D.v,D.tu,D.tv]
    congr 2
    congr 1
    ext a; simp only [F,Finset.mem_insert,Finset.mem_singleton]; tauto
  have hS : chordSet s = insert (normChord D.u D.v) (insert (normChord D.r D.w) C) := by
    rw [chordSet_two s D.u D.r,D.su,D.sr]
    rw [show ({D.u,D.v,D.r,D.w} : Finset _) = F from rfl,outsideChords_eq s t F D.rest]
  have hn (a b : Fin (2*N)) (ha : a ∈ F) (hb : b ∈ F) : normChord a b ∉ C := normChord_notMem t F a b ha hb
  have hTne := normChord_ne D.u D.r D.v D.w D.huv D.huw D.hvr.symm D.hrw
  have hSne := normChord_ne D.u D.v D.r D.w D.hur D.huw D.hvr D.hvw
  rw [cyclicRank_sum t W,cyclicRank_sum s W,hT,hS]
  rw [Finset.sum_insert (by simp [hTne,hn D.u D.r (by simp [F]) (by simp [F])]),
    Finset.sum_insert (hn _ _ (by simp [F]) (by simp [F])),
    Finset.sum_insert (by simp [hSne,hn D.u D.v (by simp [F]) (by simp [F])]),
    Finset.sum_insert (hn _ _ (by simp [F]) (by simp [F]))]
  simp_rw [meetWeight_norm]
  omega

end OG.L1
