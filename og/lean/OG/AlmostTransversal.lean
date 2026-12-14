/- SPDX-License-Identifier: Apache-2.0 -/
import OG.CyclicRank
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

def rep {N : ℕ} (t : Matching N) (x : Fin (2*N)) := min x (t.partner x)

theorem rep_eq_iff {N : ℕ} (t : Matching N) (x y : Fin (2*N)) :
    rep t x = rep t y ↔ x = y ∨ t.partner x = y := by
  have hx := t.involutive x
  have hy := t.involutive y
  unfold rep
  rcases min_cases x (t.partner x) with h | h
  all_goals rcases min_cases y (t.partner y) with g | g
  all_goals rw [h.1,g.1]
  all_goals constructor
  all_goals intro he
  all_goals grind

theorem rep_meets {N : ℕ} (t : Matching N) (W : Finset (Fin (2*N))) (x : Fin (2*N))
    (h : x ∈ W ∨ t.partner x ∈ W) :
    rep t x < t.partner (rep t x) ∧ (rep t x ∈ W ∨ t.partner (rep t x) ∈ W) := by
  unfold rep
  by_cases hx : x < t.partner x
  · rw [min_eq_left hx.le]; exact ⟨hx,h⟩
  · have ht := lt_of_le_of_ne (le_of_not_gt hx) (t.noFixed x)
    rw [min_eq_right ht.le,t.involutive x]
    exact ⟨ht,h.symm⟩

/-- A doubled chord and an omitted chord suffice, provided every cyclic
    interval containing the doubled chord meets the omitted chord. -/
theorem almost_transversal_isBasis {N : ℕ} (t : Matching N)
    (I : Finset (Fin (2*N))) (e f a b : Fin (2*N))
    (hcard : I.card = N) (hef : t.partner e = f) (hab : t.partner a = b)
    (heI : e ∈ I) (hfI : f ∈ I) (haI : a ∉ I) (hbI : b ∉ I)
    (hrest : ∀ x ∈ I, x ≠ e → x ≠ f → t.partner x ∉ I)
    (hW : ∀ (j : Fin (2*N)) (k : Fin (2*N+1)),
      e ∈ cycInterval N j.val k.val → f ∈ cycInterval N j.val k.val →
      a ∈ cycInterval N j.val k.val ∨ b ∈ cycInterval N j.val k.val) : IsBasis t I := by
  refine ⟨hcard,?_⟩
  intro j k
  let W := cycInterval N j.val k.val
  let fn := fun x => if x = f ∧ e ∈ W then rep t a else rep t x
  change (I ∩ W).card ≤ cyclicRank t W
  unfold cyclicRank
  apply Finset.card_le_card_of_injOn fn
  · intro x hx
    obtain ⟨hxI,hxW⟩ := Finset.mem_inter.mp hx
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
    dsimp [fn]
    split_ifs with hh
    · have haa := hW j k hh.2 (hh.1 ▸ hxW)
      exact rep_meets t W a (by simpa only [hab] using haa)
    · exact rep_meets t W x (Or.inl hxW)
  · intro x hx y hy heq
    obtain ⟨hxI,hxW⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyI,hyW⟩ := Finset.mem_inter.mp hy
    dsimp [fn] at heq
    split_ifs at heq with hx hy hy
    · exact hx.1.trans hy.1.symm
    · rcases (rep_eq_iff t a y).mp heq with he | he
      · exact False.elim (haI (he.symm ▸ hyI))
      · exact False.elim (hbI (hab ▸ (he.symm ▸ hyI)))
    · rcases (rep_eq_iff t x a).mp heq with he | he
      · exact False.elim (haI (he ▸ hxI))
      · have hxB : x = b := by
          have hh := congrArg t.partner he
          simpa only [t.involutive x,hab] using hh
        exact False.elim (hbI (hxB ▸ hxI))
    · rcases (rep_eq_iff t x y).mp heq with he | he
      · exact he
      · by_cases hxe : x = e
        · subst x
          have hyf : y = f := he.symm.trans hef
          exact False.elim (hy ⟨hyf,hxW⟩)
        · by_cases hxf : x = f
          · have hyp : y = e := by
              have hfe : t.partner f = e := by rw [← hef,t.involutive e]
              simpa only [hxf,hfe] using he.symm
            exact False.elim (hx ⟨hxf,hyp ▸ hyW⟩)
          · exact False.elim (hrest x hxI hxe hxf (he.symm ▸ hyI))

end OG.L1
