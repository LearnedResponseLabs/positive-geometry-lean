/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualPolygonCycle
import Laminar.StackGeometry

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

lemma dual_supported_same_side {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3),a < b → b < c → 0 < orient X ![a,b,c])
    (a b c d : Fin (m+3)) (hab : a ≠ b)
    (hF : SupportingIn X Finset.univ {a,b}) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) :
    ¬ (dualSideAffine (X a) (X b) (X c)<0 ∧ 0<dualSideAffine (X a) (X b) (X d)) := by
  obtain ⟨g,hgz,hgp⟩ := hF.2.2
  have hgc := hgp c (Finset.mem_univ _) (by simp [hca,hcb])
  have hgd := hgp d (Finset.mem_univ _) (by simp [hda,hdb])
  have hfz (i) (hi : i ∈ ({a,b} : Finset (Fin (m+3)))) : dualSideAffine (X a) (X b) (X i)=0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact dual_side_zero_left _ _
    · exact dual_side_zero_right _ _
  obtain ⟨r,hr⟩ := form_multiple_on X (dual_polygon_generalPosition X hpos)
    (Finset.card_pair hab) (dualSideAffine (X a) (X b)) g hfz hgz hgc.ne'
  intro hh
  have hc := hh.1
  have hd := hh.2
  rw [hr] at hc hd
  change r*g (X c)<0 at hc
  change 0<r*g (X d) at hd
  have hrneg : r<0 := by
    by_contra hn
    have hp := mul_nonneg (le_of_not_gt hn) hgc.le
    linarith
  have hn := mul_neg_of_neg_of_pos hrneg hgd
  linarith

lemma dual_supporting_pair_adjacent {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3),a < b → b < c → 0 < orient X ![a,b,c])
    (F : Finset (Fin (m+3))) (hF : SupportingIn X Finset.univ F) :
    F={0,Fin.last (m+2)} ∨ ∃ i : Fin (m+2),F={i.castSucc,i.succ} := by
  classical
  obtain ⟨a,b,hab,hFab⟩ := Finset.card_eq_two.mp hF.2.1
  have hord : ∃ a b : Fin (m+3),a < b ∧ F={a,b} := by
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,b,h,hFab⟩
    · exact ⟨b,a,h,hFab.trans (Finset.pair_comm _ _)⟩
  obtain ⟨a,b,hab,rfl⟩ := hord
  by_cases hwrap : a=0 ∧ b=Fin.last (m+2)
  · exact Or.inl (by rw [hwrap.1,hwrap.2])
  by_cases hs : b.val=a.val+1
  · let i : Fin (m+2) := ⟨a.val,by have := b.isLt; omega⟩
    refine Or.inr ⟨i,?_⟩
    have hia : i.castSucc=a := Fin.ext rfl
    have hib : i.succ=b := Fin.ext hs.symm
    rw [hia,hib]
  · let c : Fin (m+3) := ⟨a.val+1,by have := b.isLt; omega⟩
    have hac : a<c := by change a.val<a.val+1; omega
    have hcb : c<b := by change a.val+1<b.val; have := hab; change a.val<b.val at this; omega
    have hneg : dualSideAffine (X a) (X b) (X c)<0 := by
      rw [dual_side_affine_apply,flip_side_swap,flip_side_orient]
      exact neg_neg_of_pos (hpos a c b hac hcb)
    by_cases ha : a=0
    · have hbl : b<Fin.last (m+2) := lt_of_le_of_ne (Fin.le_last _) (by tauto)
      have hposd : 0<dualSideAffine (X a) (X b) (X (Fin.last (m+2))) := by
        rw [dual_side_affine_apply,flip_side_orient]
        exact hpos a b _ hab hbl
      exact False.elim (dual_supported_same_side X hpos a b c (Fin.last (m+2)) hab.ne
        hF hac.ne.symm hcb.ne (by rw [ha]; simp) hbl.ne.symm ⟨hneg,hposd⟩)
    · have h0a : (0 : Fin (m+3))<a := Fin.pos_iff_ne_zero.mpr ha
      have hposd : 0<dualSideAffine (X a) (X b) (X 0) := by
        rw [dual_side_affine_apply,flip_side_cyclic,flip_side_orient]
        exact hpos 0 a b h0a hab
      exact False.elim (dual_supported_same_side X hpos a b c 0 hab.ne
        hF hac.ne.symm hcb.ne h0a.ne (h0a.trans hab).ne ⟨hneg,hposd⟩)

lemma dual_supporting_rotation {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3),a < b → b < c → 0 < orient X ![a,b,c])
    (F : Finset (Fin (m+3))) (hF : SupportingIn X Finset.univ F) :
    ∃ σ : Equiv.Perm (Fin (m+3)),F={σ 0,σ (Fin.last (m+2))} ∧
      ∀ a b c : Fin (m+3),a < b → b < c → 0 < orient (X ∘ σ) ![a,b,c] := by
  rcases dual_supporting_pair_adjacent X hpos F hF with hwrap|⟨i,hi⟩
  · exact ⟨Equiv.refl _,hwrap,hpos⟩
  · refine ⟨finCycle i.succ,?_,dual_polygon_cycle X hpos i.succ⟩
    have h0 : finCycle i.succ (0 : Fin (m+3))=i.succ := by simp [finCycle]
    have hl : finCycle i.succ (Fin.last (m+2))=i.castSucc := by
      apply Fin.ext
      change (m+2+(i.val+1)) % (m+3)=i.val
      rw [show m+2+(i.val+1)=(m+3)+i.val by omega,Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
    rw [h0,hl,hi,Finset.pair_comm]

end Laminar
