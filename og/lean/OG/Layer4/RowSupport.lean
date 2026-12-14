/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.MovePosition
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace OG.L4

lemma movePos_injective {N : ℕ} (hN : 3 ≤ N) : Function.Injective (@movePos N) := by
  intro a b he
  apply moveEdge_injective hN
  apply Fin.ext
  exact congrArg (fun q => q-1) he

lemma row_level_bounds {N : ℕ} (r : GridPair N) :
    min (mu N r.k) (mu N r.l) ≤ mu N r.k ∧
    min (mu N r.k) (mu N r.l) ≤ mu N r.l ∧
    ∀ j, r.k ≤ j → j < r.l →
      1 ≤ j ∧ j+1 ≤ N ∧ min (mu N r.k) (mu N r.l) ≤ min (N-1-j) (j-1) := by
  refine ⟨min_le_left _ _,min_le_right _ _,?_⟩
  intro j hj hjl
  rw [pair_level]
  have := r.hk; have := r.hkl; have := r.hl
  omega

lemma mem_rowSupport_move {N : ℕ} (hN : 3 ≤ N) (r : GridPair N) (m : GridMove N) :
    movePos m ∈ rowSupport N r.k r.l ↔
      if m.spike then (m.p=r.k ∨ m.p=r.l) ∧ min (mu N r.k) (mu N r.l) ≤ m.c
      else r.k ≤ m.p ∧ m.p < r.l ∧ m.c=min (mu N r.k) (mu N r.l) := by
  let cs := min (mu N r.k) (mu N r.l)
  have hr := row_level_bounds r
  have mp := m.hp
  have mb := move_bounds m
  unfold rowSupport
  change movePos m ∈ ((Finset.Ico r.k r.l).image fun j => posE j cs) ∪
    ((Finset.Ico cs (mu N r.k)).image fun c => posS r.k c) ∪
    ((Finset.Ico cs (mu N r.l)).image fun c => posS r.l c) ↔ _
  constructor
  · intro he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨j,hj,hpos⟩ := Finset.mem_image.mp he
        have hjb := Finset.mem_Ico.mp hj
        have hv := hr.2.2 j hjb.1 hjb.2
        have hi : m=moveE N j cs hv.1 hv.2.1 hv.2.2 := movePos_injective hN (by
          simpa [movePos,moveE] using hpos.symm)
        rw [hi]
        simp only [moveE,Bool.false_eq_true,↓reduceIte]
        exact ⟨hjb.1,hjb.2,rfl⟩
      · obtain ⟨c,hc,hpos⟩ := Finset.mem_image.mp he
        have hcb := Finset.mem_Ico.mp hc
        have hi : m=moveS N r.k c r.hk (by have := r.hkl; have := r.hl; omega) hcb.2 :=
          movePos_injective hN (by simpa [movePos,moveS] using hpos.symm)
        rw [hi]
        simpa [moveS,cs] using hcb.1
    · obtain ⟨c,hc,hpos⟩ := Finset.mem_image.mp he
      have hcb := Finset.mem_Ico.mp hc
      have hi : m=moveS N r.l c (by have := r.hk; have := r.hkl; omega) r.hl hcb.2 :=
        movePos_injective hN (by simpa [movePos,moveS] using hpos.symm)
      rw [hi]
      simpa [moveS,cs] using hcb.1
  · intro hh
    cases hs : m.spike
    · simp only [hs,Bool.false_eq_true,↓reduceIte] at hh
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨m.p,Finset.mem_Ico.mpr ⟨hh.1,hh.2.1⟩,?_⟩
      simp only [movePos,hs,Bool.false_eq_true,↓reduceIte,hh.2.2,cs]
    · simp only [hs,↓reduceIte] at hh
      have hm := moveS_bounds m hs
      rcases hh.1 with hp | hp
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨m.c,Finset.mem_Ico.mpr ⟨hh.2,by rw [← hp]; exact hm.2⟩,?_⟩
        simp only [movePos,hs,↓reduceIte,hp]
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨m.c,Finset.mem_Ico.mpr ⟨hh.2,by rw [← hp]; exact hm.2⟩,?_⟩
        simp only [movePos,hs,↓reduceIte,hp]

end OG.L4
