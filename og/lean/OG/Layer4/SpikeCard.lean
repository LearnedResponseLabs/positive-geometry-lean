/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.PivotMatrix
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

def spikeCode {N : ℕ} (m : GridMove N) (hs : m.spike=true) : Σ p : Fin N, Fin (mu N (p.val+1)) :=
  ⟨⟨m.p-1,by have := m.hp; have := (moveS_bounds m hs).1; omega⟩,
    ⟨m.c,by have hh := (moveS_bounds m hs).2; have hp := m.hp; simpa only [Nat.sub_add_cancel hp] using hh⟩⟩

lemma spike_card (N : ℕ) : (Finset.univ.filter fun m : GridMove N => m.spike=true).card=vCount N := by
  have he : (Finset.univ.filter fun m : GridMove N => m.spike=true).card=
      (Finset.univ : Finset (Σ p : Fin N, Fin (mu N (p.val+1)))).card := by
    apply Finset.card_bij (fun m hm => spikeCode m ((Finset.mem_filter.mp hm).2))
    · intro m hm; exact Finset.mem_univ _
    · intro a ha b hb he
      have hp := congrArg (fun x => x.1.val) he
      have hc := congrArg (fun x => x.2.val) he
      have hap := a.hp; have hbp := b.hp
      have hsa := (Finset.mem_filter.mp ha).2
      have hsb := (Finset.mem_filter.mp hb).2
      apply GridMove.ext
      · dsimp only [spikeCode] at hp; omega
      · exact hc
      · exact hsa.trans hsb.symm
    · intro x hx
      rcases x with ⟨p,c⟩
      let m := moveS N (p.val+1) c.val (by omega) (by have := p.isLt; omega) c.isLt
      refine ⟨m,by simp [m,moveS],?_⟩
      simp only [spikeCode,m,moveS,Nat.add_sub_cancel]
      rfl
  rw [he,Finset.card_univ,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [vCount_range]
  exact Fin.sum_univ_eq_sum_range (fun p => mu N (p+1)) N

lemma pivot_det_abs {N : ℕ} (hN : 3 ≤ N) : |(@pivotEntries N).det|=2^vCount N := by
  rw [det_upper_rank _ movePos (movePos_injective hN) pivot_upper,Finset.abs_prod]
  have hd (m : GridMove N) : |pivotEntries m m|=if m.spike then (2 : ℤ) else 1 := by
    rw [pivot_diagonal]
    cases m.spike <;> split_ifs <;> norm_num
  simp_rw [hd]
  rw [← Finset.prod_filter]
  simp only [Finset.prod_const,spike_card]

lemma level_det_abs {N : ℕ} (hN : 3 ≤ N) : |(@levelIncidence N).det|=2^vCount N := by
  rw [← finalRows_det hN]
  have hp := Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl (GridMove N)) (pivotEquiv N) (@finalRows N)
  have he : (@finalRows N).submatrix (Equiv.refl _) (pivotEquiv N) = pivotEntries := by
    ext r m
    exact pivot_entries r m
  rw [he] at hp
  rw [← hp]
  exact pivot_det_abs hN

end OG.L4
