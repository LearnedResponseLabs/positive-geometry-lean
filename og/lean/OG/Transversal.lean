/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Necklace
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

/-- One chosen endpoint of every chord. -/
def Transversal {N : ℕ} (t : Matching N) (I : Finset (Fin (2*N))) : Prop :=
  ∀ x, x ∈ I ↔ t.partner x ∉ I

theorem transversal_card {N : ℕ} (t : Matching N) (I : Finset (Fin (2*N)))
    (h : Transversal t I) : I.card = N := by
  classical
  have hp : Function.Injective t.partner := t.involutive.injective
  have hm (x) : x ∈ I.image t.partner ↔ t.partner x ∈ I := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [t.involutive y] using hy
    · intro hx
      exact ⟨t.partner x,hx,t.involutive x⟩
  have hd : Disjoint I (I.image t.partner) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (h x).mp hx ((hm x).mp hy)
  have hu : I ∪ I.image t.partner = Finset.univ := by
    ext x
    simp only [Finset.mem_union, hm, Finset.mem_univ, iff_true]
    by_cases hx : x ∈ I
    · exact Or.inl hx
    · exact Or.inr (by by_contra hn; exact hx ((h x).mpr hn))
  have hc := Finset.card_union_of_disjoint hd
  rw [hu, Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective I hp] at hc
  omega

theorem transversal_isBasis {N : ℕ} (t : Matching N) (I : Finset (Fin (2*N)))
    (h : Transversal t I) : IsBasis t I := by
  refine ⟨transversal_card t I h, ?_⟩
  intro j k
  let W := cycInterval N j.val k.val
  change (I ∩ W).card ≤ cyclicRank t W
  unfold cyclicRank
  apply Finset.card_le_card_of_injOn (fun x => min x (t.partner x))
  · intro x hx
    have hxI := (Finset.mem_inter.mp hx).1
    have hxW := (Finset.mem_inter.mp hx).2
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxlt : x < t.partner x
    · rw [min_eq_left hxlt.le]
      exact ⟨hxlt,Or.inl hxW⟩
    · have ht : t.partner x < x := lt_of_le_of_ne (le_of_not_gt hxlt) (t.noFixed x)
      rw [min_eq_right ht.le, t.involutive x]
      exact ⟨ht,Or.inr hxW⟩
  · intro x hx y hy he
    have hxI := (Finset.mem_inter.mp hx).1
    have hyI := (Finset.mem_inter.mp hy).1
    have hnx := (h x).mp hxI
    have hny := (h y).mp hyI
    dsimp only at he
    rcases min_cases x (t.partner x) with hx' | hx'
    all_goals rcases min_cases y (t.partner y) with hy' | hy'
    all_goals rw [hx'.1,hy'.1] at he
    · exact he
    · exact False.elim (hny (he ▸ hxI))
    · exact False.elim (hnx (he.symm ▸ hyI))
    · exact t.involutive.injective he

theorem necklace_transversal {N : ℕ} (t : Matching N) (i : Fin (2*N)) :
    Transversal t (necklace t i) := by
  intro x
  simp only [necklace, Finset.mem_filter, Finset.mem_univ, true_and,t.involutive x]
  have hn : x.val ≠ (t.partner x).val := fun he => t.noFixed x (Fin.ext he.symm)
  rw [step_formula i.isLt x.isLt, step_formula i.isLt (t.partner x).isLt]
  split_ifs <;> omega

theorem necklace_isBasis {N : ℕ} (t : Matching N) (i : Fin (2*N)) :
    IsBasis t (necklace t i) := transversal_isBasis t _ (necklace_transversal t i)

/-- Flipping one chosen endpoint preserves the transversal property. -/
theorem transversal_flip {N : ℕ} (t : Matching N) (I : Finset (Fin (2*N)))
    (h : Transversal t I) (x : Fin (2*N)) (hx : x ∈ I) :
    Transversal t (insert (t.partner x) (I.erase x)) := by
  intro y
  have hn := (h x).mp hx
  have hy := h y
  have hpi : t.partner y = t.partner x ↔ y = x := t.involutive.injective.eq_iff
  have hpx : t.partner y = x ↔ y = t.partner x := by
    constructor
    · intro he; simpa only [t.involutive y] using congrArg t.partner he
    · rintro rfl; exact t.involutive x
  simp only [Finset.mem_insert, Finset.mem_erase, hpi, hpx]
  by_cases hyx : y = x
  · subst y; simp_all [t.noFixed x]
  · by_cases hyp : y = t.partner x
    · subst y; simp_all [t.noFixed x,t.involutive x]
    · simp_all

/-- Identification of the frozen list-based pivot with its set formula. -/
theorem pivotP_eq {N : ℕ} (t : Matching N) (i : Fin (2*N)) :
    fPivotP t i = insert (t.partner (next i)) ((necklace t i).erase (next i)) := by
  ext x
  simp only [fPivotP, Raw.fPivotP, Raw.pivot, Finset.mem_filter, Finset.mem_univ,
    true_and, encode_length, Finset.mem_insert, Finset.mem_erase, necklace]
  have hg : t.encode.getD ((i.val+1) % (2*N)) 0 = (t.partner (next i)).val := encode_get t (next i)
  rw [hg]
  simp only [List.mem_filter, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    bne_iff_ne, List.contains_iff_mem, beq_iff_eq, Raw.necklace, List.mem_filter,
    List.mem_range, encode_length, decide_eq_true_eq, encode_get, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hx := x.isLt
  change (_ ∧ _) ↔ _
  simp only [ne_eq, ← Fin.val_inj]
  dsimp only [next]
  tauto

end OG.L1

namespace OG
open L1
theorem forced_pivot_basis {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : liftable t i) :
    IsBasis t (fPivotP t i) := by
  rw [pivotP_eq]
  exact transversal_isBasis t _ (transversal_flip t _ (necklace_transversal t i) (next i)
    (necklace_liftable t i hi).2.1)
end OG
#print axioms OG.forced_pivot_basis
