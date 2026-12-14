/- SPDX-License-Identifier: Apache-2.0 -/
import OG.BCIntervalCore
import OG.ExchangeCount
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem swap_first_weight {N : ℕ} (p a b c d : Fin (2*N))
    (hc : c ≠ p ∧ c ≠ next p) (hd : d ≠ p ∧ d ≠ next p) :
    crossWeight (((Equiv.swap p (next p)) a).val,b.val) (c.val,d.val) =
      crossWeight (a.val,b.val) (c.val,d.val) := by
  by_cases ha : a = p
  · subst a
    rw [Equiv.swap_apply_left]
    exact (adjacent_spectator p b c d hc hd).symm
  by_cases haq : a = next p
  · subst a
    rw [Equiv.swap_apply_right]
    exact adjacent_spectator p b c d hc hd
  rw [Equiv.swap_apply_of_ne_of_ne ha haq]

theorem swap_cross_weight {N : ℕ} (p a b c d : Fin (2*N))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hn : ¬(p ∈ ({a,b,c,d} : Finset _) ∧ next p ∈ ({a,b,c,d} : Finset _))) :
    crossWeight (((Equiv.swap p (next p)) a).val,((Equiv.swap p (next p)) b).val)
      (((Equiv.swap p (next p)) c).val,((Equiv.swap p (next p)) d).val) =
      crossWeight (a.val,b.val) (c.val,d.val) := by
  let F : Finset (Fin (2*N)) := {a,b,c,d}
  have away (x y : Fin (2*N)) (hxy : x ≠ y) (hx : x ∈ F) (hy : y ∈ F)
      (hxp : x = p ∨ x = next p) : y ≠ p ∧ y ≠ next p := by
    change ¬(p ∈ F ∧ next p ∈ F) at hn
    rcases hxp with hxp | hxp <;> constructor <;> intro he
    · exact hxy (hxp.trans he.symm)
    · exact hn ⟨hxp ▸ hx,he ▸ hy⟩
    · exact hn ⟨he ▸ hy,hxp ▸ hx⟩
    · exact hxy (hxp.trans he.symm)
  by_cases ha : a = p ∨ a = next p
  · have hb := away a b hab (by simp [F]) (by simp [F]) ha
    have hc := away a c hac (by simp [F]) (by simp [F]) ha
    have hd := away a d had (by simp [F]) (by simp [F]) ha
    rw [Equiv.swap_apply_of_ne_of_ne hb.1 hb.2,Equiv.swap_apply_of_ne_of_ne hc.1 hc.2,
      Equiv.swap_apply_of_ne_of_ne hd.1 hd.2]
    exact swap_first_weight p a b c d hc hd
  have ha' : a ≠ p ∧ a ≠ next p := not_or.mp ha
  rw [Equiv.swap_apply_of_ne_of_ne ha'.1 ha'.2]
  by_cases hb : b = p ∨ b = next p
  · have hc := away b c hbc (by simp [F]) (by simp [F]) hb
    have hd := away b d hbd (by simp [F]) (by simp [F]) hb
    rw [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2,Equiv.swap_apply_of_ne_of_ne hd.1 hd.2,
      crossWeight_flip_left a.val ((Equiv.swap p (next p)) b).val,
      crossWeight_flip_left a.val b.val]
    exact swap_first_weight p b a c d hc hd
  have hb' : b ≠ p ∧ b ≠ next p := not_or.mp hb
  rw [Equiv.swap_apply_of_ne_of_ne hb'.1 hb'.2]
  rw [crossWeight_symm (a.val,b.val) _,crossWeight_symm (a.val,b.val) _]
  by_cases hc : c = p ∨ c = next p
  · have hd := away c d hcd (by simp [F]) (by simp [F]) hc
    rw [Equiv.swap_apply_of_ne_of_ne hd.1 hd.2]
    exact swap_first_weight p c d a b ha' hb'
  have hc' : c ≠ p ∧ c ≠ next p := not_or.mp hc
  rw [Equiv.swap_apply_of_ne_of_ne hc'.1 hc'.2,
    crossWeight_flip_left c.val ((Equiv.swap p (next p)) d).val,
    crossWeight_flip_left c.val d.val]
  exact swap_first_weight p d c a b ha' hb'

end OG.L1
