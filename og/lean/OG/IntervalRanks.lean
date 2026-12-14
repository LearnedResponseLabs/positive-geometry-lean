/- SPDX-License-Identifier: Apache-2.0 -/
import OG.BCIntervalCore
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L1

def meetWeight {N : ℕ} (W : Finset (Fin (2*N))) (c : ℕ × ℕ) : ℕ :=
  if c.1 ∈ W.image Fin.val ∨ c.2 ∈ W.image Fin.val then 1 else 0

theorem cyclicRank_sum {N : ℕ} (t : Matching N) (W : Finset (Fin (2*N))) :
    cyclicRank t W = ∑ c ∈ chordSet t, meetWeight W c := by
  rw [chordSet_image,Finset.sum_image]
  · simp only [meetWeight,Finset.mem_image,Fin.val_inj,exists_eq_right]
    rw [← Finset.sum_filter]
    simp [cyclicRank,Finset.filter_filter]
  · intro a _ b _ h; exact Fin.ext (congrArg Prod.fst h)

theorem meetWeight_interval {N : ℕ} (j a b : Fin (2*N)) (len : ℕ) :
    meetWeight (cycInterval N j.val len) (a.val,b.val) =
      meetBit (· < len) (Raw.step (2*N) j.val a.val) (Raw.step (2*N) j.val b.val) := by
  simp only [meetWeight,Finset.mem_image,Fin.val_inj,exists_eq_right,
    cycInterval,Finset.mem_filter,Finset.mem_univ,true_and,meetBit]

theorem pivotQ_interval_excess {N : ℕ} (s : Matching N) (i : Fin (2*N)) (hi : liftable s i)
    (len : ℕ) (hb : Raw.step (2*N) (next i).val (s.partner (next i)).val < len)
    (ha : len ≤ Raw.step (2*N) (next i).val (s.partner i).val) :
    (fPivotQ s i ∩ cycInterval N (next i).val len).card =
      cyclicRank s (cycInterval N (next i).val len) + 1 := by
  let W := cycInterval N (next i).val len
  have hbW : s.partner (next i) ∈ W := by simpa only [W,cycInterval,Finset.mem_filter,Finset.mem_univ,true_and] using hb
  have haW : s.partner i ∉ W := by simpa only [W,cycInterval,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] using ha
  have hbI := partner_not_mem_necklace s (next i)
  have he : fPivotQ s i ∩ W = insert (s.partner (next i)) (necklace s (next i) ∩ W) := by
    rw [pivotQ_from_next]
    ext x
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_erase]
    grind
  rw [he,Finset.card_insert_of_notMem (by simp [hbI]),necklace_interval_rank]

end OG.L1
