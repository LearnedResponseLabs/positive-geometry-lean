/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistBarycenter

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}
set_option maxHeartbeats 1000000

lemma coexist_update_absent (Z : Config n 3) (q : Fin 4 → Fin n) (p : Fin n)
    (hp : p ∉ coexistQuadLabels q) (z : Fin 3 → ℝ) : orient (Function.update Z p z) q = orient Z q := by
  have he : (Function.update Z p z) ∘ q = Z ∘ q := by
    funext i
    exact Function.update_of_ne (fun hh => hp (mem_coexistQuadLabels.mpr ⟨i, hh⟩)) z Z
  change (homog ((Function.update Z p z) ∘ q)).det = _
  rw [he]
  rfl

lemma coexist_bary_positive {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    (X : Config n 3) (hX : GeneralPosition X)
    (hs : Stacking X (insert p S) (insert (insert p F) K))
    (Z : Config n 3) (hZ : CoexistPartial S K X Z)
    (q : Fin 4 → Fin n) (hq : CoexistRequired (insert p S) (insert (insert p F) K) q)
    (hQt : coexistQuadLabels q ≠ insert p F) :
    0 < orient X q * orient (Function.update Z p (coexistBary F Z)) q := by
  have hne := coexist_orient_ne X hX q hq.1
  by_cases hpq : p ∈ coexistQuadLabels q
  · obtain ⟨j, hj⟩ := mem_coexistQuadLabels.mp hpq
    obtain ⟨U, ⟨hU, hFU⟩, huniq⟩ := hu
    have hu' : ∃! T, T ∈ K ∧ F ⊆ T := ⟨U, ⟨hU, hFU⟩, huniq⟩
    have hpF : p ∉ F := fun hh => hp (h.tile_subset U hU (hFU hh))
    have hpos (r : Fin n) (hr : r ∈ F) (hi : Function.Injective (Function.update q j r)) :
        0 < orient X q * orient Z (Function.update q j r) := by
      apply (coexist_sign_eq_iff_mul_pos hne).mp
      exact (hZ _ (coexist_required_replace h hp hF hu' hq j hj r hr hi)).trans
        (coexist_reference_replace_sign h hp hF hu' X hX hs hq j hj r hr hi)
    have hnonneg (r : Fin n) (hr : r ∈ F) : 0 ≤ orient X q * orient Z (Function.update q j r) := by
      by_cases hi : Function.Injective (Function.update q j r)
      · exact (hpos r hr hi).le
      · rw [coexist_orient_noninjective Z _ hi, mul_zero]
    obtain ⟨r, hr, hrQ⟩ : ∃ r ∈ F, r ∉ coexistQuadLabels q := by
      by_contra hh
      have hsub : insert p F ⊆ coexistQuadLabels q := Finset.insert_subset hpq (by
        intro a ha; by_contra hn; exact hh ⟨a, ha, hn⟩)
      apply hQt
      apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [Finset.card_insert_of_notMem hpF, hF, coexistQuadLabels_card hq.1]
    have hi := coexist_update_injective q hq.1 j r (fun hh => hrQ (Finset.mem_of_mem_erase hh))
    have hsum : 0 < ∑ r ∈ F, orient X q * orient Z (Function.update q j r) :=
      Finset.sum_pos' hnonneg ⟨r, hr, hpos r hr hi⟩
    rw [← hj, coexistBary_orient F hF Z q hq.1 j]
    have he : orient X q * ((1/3 : ℝ) * ∑ r ∈ F, orient Z (Function.update q j r)) =
        (1/3 : ℝ) * ∑ r ∈ F, orient X q * orient Z (Function.update q j r) := by
      rw [← Finset.mul_sum]
      ring
    rw [he]
    exact mul_pos (by norm_num) hsum
  · rw [coexist_update_absent Z q p hpq]
    exact (coexist_sign_eq_iff_mul_pos hne).mp (hZ q (coexist_required_old h hp hF hu hq hpq))

lemma coexist_tile_coefficient {S F U : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p w : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    (hU : U ∈ K) (hFU : F ⊆ U) (hw : w ∈ U) (hwF : w ∉ F)
    (X : Config n 3) (hX : GeneralPosition X)
    (hs : Stacking X (insert p S) (insert (insert p F) K))
    (Z : Config n 3) (hZ : CoexistPartial S K X Z)
    (q : Fin 4 → Fin n) (hq : CoexistRequired (insert p S) (insert (insert p F) K) q)
    (hQt : coexistQuadLabels q = insert p F) :
    orient (Function.update Z p (coexistBary F Z)) q = 0 ∧
      0 < orient X q * (-orient (Function.update Z p (Z w)) q) := by
  have hpq : p ∈ coexistQuadLabels q := by rw [hQt]; simp
  obtain ⟨j, hj⟩ := mem_coexistQuadLabels.mp hpq
  have hpF : p ∉ F := fun hh => hp (h.tile_subset U hU (hFU hh))
  refine ⟨?_, ?_⟩
  · rw [← hj]
    exact coexistBary_tile_zero hF Z q hq.1 j (by rwa [hj]) (by rwa [hj])
  · obtain ⟨hr, hsref⟩ := coexist_tile_replace h hp hF hu hU hFU hw hwF X hX hs q hq.1 j hj hQt
    apply (coexist_sign_eq_iff_mul_pos (coexist_orient_ne X hX q hq.1)).mp
    rw [← hj, coexist_orient_update_config Z q hq.1 j, coexist_row_label, Left.sign_neg,
      hZ _ hr, hsref, neg_neg]

end Laminar
