/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Values
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 PG.LinearAlgebra
namespace CyclicPoint.Layer6

lemma pairBlock_pf (m : ℕ) (σ : ℕ → ℝ) :
    pf (pairBlock (2*m) σ) = ∏ a ∈ Finset.range m, σ a := by
  induction m generalizing σ with
  | zero => simp [pf]
  | succ m ih =>
    rw [pf_expand, Finset.sum_eq_single (0 : Fin (2*m+1))]
    · have hsub : (pairBlock (2*(m+1)) σ).submatrix (pfDelete 0) (pfDelete 0) =
          pairBlock (2*m) (fun a => σ (a+1)) := by
        ext i j
        have hi : (i.val+2)/2=i.val/2+1 := by omega
        have hj : (j.val+2)/2=j.val/2+1 := by omega
        have he : (i.val+2+1=j.val+2) ↔ i.val+1=j.val := by omega
        have hf : (j.val+2+1=i.val+2) ↔ j.val+1=i.val := by omega
        have hp : ∀ a : ℕ, Even (a+2) ↔ Even a := by
          intro a
          constructor
          · rintro ⟨b,hb⟩
            exact ⟨b-1,by omega⟩
          · rintro ⟨b,hb⟩
            exact ⟨b+1,by omega⟩
        simp [Matrix.submatrix_apply, pairBlock, pfDelete, hi, hj, he, hf, hp]
      have hentry : pairBlock (2*(m+1)) σ 0 (pfPartner (0 : Fin (2*m+1))) = σ 0 := by
        norm_num [pairBlock, pfPartner, Nat.mod_eq_of_lt (by omega : 1<2*(m+1))]
      rw [hentry, hsub, ih]
      simpa [Finset.prod_range_succ', mul_comm]
    · intro j _ hj
      have hjv : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
      have hz : pairBlock (2*(m+1)) σ 0 (pfPartner j) = 0 := by
        simp [pairBlock, pfPartner, hj]
      rw [hz]
      simp
    · simp
end CyclicPoint.Layer6
