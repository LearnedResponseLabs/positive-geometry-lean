/- SPDX-License-Identifier: Apache-2.0 -/
import OG.PivotResidual
namespace OG.L1

theorem one_difference_decompose {α : Type*} [DecidableEq α] (P S : Finset α) (p q : α)
    (hcard : P.card = S.card) (hne : P ≠ S)
    (hp : p ∈ P) (hps : p ∈ S) (hq : q ∉ P) (hqs : q ∉ S)
    (hu : ∀ x ∈ P, x ∉ S → ∀ y ∈ P, y ∉ S → x = y) :
    ∃ K x y, p ∉ K ∧ q ∉ K ∧ x ∉ K ∧ y ∉ K ∧
      p ≠ x ∧ p ≠ y ∧ q ≠ x ∧ q ≠ y ∧ x ≠ y ∧
      P = insert p (insert x K) ∧ S = insert p (insert y K) ∧
      x ∈ P ∧ x ∉ S ∧ y ∈ S ∧ y ∉ P := by
  classical
  have hxex : ∃ x ∈ P, x ∉ S := by
    by_contra hh
    push Not at hh
    exact hne (Finset.eq_of_subset_of_card_le hh hcard.ge)
  have hyex : ∃ y ∈ S, y ∉ P := by
    by_contra hh
    push Not at hh
    exact hne (Finset.eq_of_subset_of_card_le hh hcard.le).symm
  obtain ⟨x,hxP,hxS⟩ := hxex
  obtain ⟨y,hyS,hyP⟩ := hyex
  have hpx : p ≠ x := fun h => hxS (h ▸ hps)
  have hpy : p ≠ y := fun h => hyP (h ▸ hp)
  have hqx : q ≠ x := fun h => hq (h.symm ▸ hxP)
  have hqy : q ≠ y := fun h => hqs (h.symm ▸ hyS)
  have hxy : x ≠ y := fun h => hyP (h ▸ hxP)
  have her : P.erase x = S.erase y := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      have hzP := (Finset.mem_erase.mp hz).2
      have hzx := (Finset.mem_erase.mp hz).1
      apply Finset.mem_erase.mpr
      constructor
      · intro h; exact hyP (h ▸ hzP)
      · by_contra hzS
        exact hzx (hu z hzP hzS x hxP hxS)
    · rw [Finset.card_erase_of_mem hxP,Finset.card_erase_of_mem hyS,hcard]
  let K := (P.erase x).erase p
  have hiK : p ∉ K := Finset.notMem_erase p _
  have hqK : q ∉ K := fun h => hq (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hxK : x ∉ K := fun h => Finset.notMem_erase x P (Finset.mem_of_mem_erase h)
  have hyK : y ∉ K := fun h => hyP (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  refine ⟨K,x,y,hiK,hqK,hxK,hyK,hpx,hpy,hqx,hqy,hxy,?_,?_,hxP,hxS,hyS,hyP⟩
  · ext z
    simp only [K,Finset.mem_insert,Finset.mem_erase]
    grind
  · have hK : K = (S.erase y).erase p := congrArg (fun T => T.erase p) her
    rw [hK]
    ext z
    simp only [Finset.mem_insert,Finset.mem_erase]
    grind

end OG.L1
