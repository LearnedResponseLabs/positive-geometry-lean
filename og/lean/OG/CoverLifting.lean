/- SPDX-License-Identifier: Apache-2.0 -/
import OG.CoverRaises
import OG.CrossingBound
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem resolves_lower_not_top {N : ℕ} (s t : Matching N) (h : Resolves s t) : s ≠ top N := by
  obtain ⟨x,y,z,w,hxy,hyz,hzw,htx,hty,hs,hrest⟩ := resolves_cases s t h
  intro he
  rw [he] at hs
  have hx := x.isLt; have hy := y.isLt; have hz := z.isLt; have hw := w.isLt
  rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
  all_goals have h1v := congrArg Fin.val h1
  all_goals have h2v := congrArg Fin.val h2
  all_goals simp only [top] at h1v h2v
  all_goals split_ifs at h1v h2v <;> omega

theorem cover_raise_available {N : ℕ} (s t : Matching N) (hst : Covers s t) : ∃ i, liftable s i :=
  liftable_exists s (resolves_lower_not_top s t hst.1)

theorem valid_raises_invariant {N : ℕ} (s t : Matching N) (hst : Covers s t)
    (is : List (Fin (2*N))) (hv : ValidRaises s t is) :
    Covers (raised s is) (raised t is) ∧ xing (raised s is) = xing s + is.length := by
  induction is generalizing s t with
  | nil => exact ⟨hst,by simp [raised]⟩
  | cons i is ih =>
    obtain ⟨hn,hs,hr⟩ := hv
    have hraise := cover_raise_all s t hst hn i hs
    obtain ⟨hc,hx⟩ := ih (exchange s i) (exchange t i) hraise.2 hr
    change Covers (raised (exchange s i) is) (raised (exchange t i) is) ∧ _
    refine ⟨hc,?_⟩
    change xing (raised (exchange s i) is) = xing s + (i :: is).length
    rw [hx,xing_raise s i hs,List.length_cons]
    omega

theorem valid_raises_bound {N : ℕ} (s t : Matching N) (hst : Covers s t)
    (is : List (Fin (2*N))) (hv : ValidRaises s t is) :
    is.length ≤ N.choose 2 - 1 - xing s := by
  obtain ⟨hc,hx⟩ := valid_raises_invariant s t hst is hv
  have hh := hc.2
  have hb := xing_le_choose (raised t is)
  omega

theorem cover_raise_terminal {N : ℕ} (s t : Matching N) (hst : Covers s t) :
    ∃ is, ValidRaises s t is ∧ Adjacent (raised s is) (raised t is) := by
  generalize hm : N.choose 2 - 1 - xing s = k
  induction k using Nat.strong_induction_on generalizing s t with
  | ind k ih =>
    by_cases hn : Adjacent s t
    · exact ⟨[],True.intro,by simpa [raised] using hn⟩
    obtain ⟨i,hs⟩ := cover_raise_available s t hst
    have hraise := cover_raise_all s t hst hn i hs
    have hx := xing_raise s i hs
    have hb := xing_le_choose (exchange t i)
    have hc := hraise.2.2
    have hk : N.choose 2 - 1 - xing (exchange s i) < k := by omega
    obtain ⟨is,hv,ha⟩ := ih _ hk (exchange s i) (exchange t i) hraise.2 rfl
    exact ⟨i :: is,⟨hn,hs,hv⟩,ha⟩

end OG.L1
namespace OG
open L1

theorem cover_lifting {N : ℕ} (s t : Matching N) (hst : Covers s t) :
    (¬ Adjacent s t → (∃ i, liftable s i) ∧
      ∀ i, liftable s i → liftable t i ∧ Covers (exchange s i) (exchange t i)) ∧
    (∀ is, ValidRaises s t is → Covers (raised s is) (raised t is) ∧
      is.length ≤ N.choose 2 - 1 - xing s) ∧
    (∃ is, ValidRaises s t is ∧ Adjacent (raised s is) (raised t is)) := by
  refine ⟨fun hn => ⟨cover_raise_available s t hst,cover_raise_all s t hst hn⟩,?_,cover_raise_terminal s t hst⟩
  intro is hv
  exact ⟨(valid_raises_invariant s t hst is hv).1,valid_raises_bound s t hst is hv⟩

end OG
#print axioms OG.cover_lifting
