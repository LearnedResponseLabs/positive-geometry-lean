/- SPDX-License-Identifier: Apache-2.0 -/
import OG.SortedPlucker
import OG.Necklace
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem adjacent_pair_signs {N : ℕ} (K : Finset (Fin (2*N))) (i x y : Fin (2*N))
    (hxi : x ≠ i) (hxq : x ≠ next i) (hyi : y ≠ i) (hyq : y ≠ next i) :
    pairSign K i x * pairSign K (next i) y = pairSign K i y * pairSign K (next i) x := by
  unfold pairSign
  rw [← pow_add,← pow_add]
  congr 1
  have hx : x.val ≠ i.val := fun h => hxi (Fin.ext h)
  have hy : y.val ≠ i.val := fun h => hyi (Fin.ext h)
  have hx' : x.val ≠ (next i).val := fun h => hxq (Fin.ext h)
  have hy' : y.val ≠ (next i).val := fun h => hyq (Fin.ext h)
  have hi := i.isLt; have hxl := x.isLt; have hyl := y.isLt
  simp only [Fin.lt_def]
  rw [next_val] at *
  split_ifs <;> omega

theorem pairSign_square {R : Type*} [CommRing R] {m : ℕ} (K : Finset (Fin m)) (a b : Fin m) :
    (pairSign K a b : R) * (pairSign K a b : R) = 1 := by
  simp only [pairSign,Int.cast_pow,Int.cast_neg,Int.cast_one,← mul_pow]
  simp

theorem adjacent_plucker_cancel {R : Type*} [CommRing R] {N : ℕ}
    (X : Matrix (Fin N) (Fin (2*N)) R) (K : Finset (Fin (2*N))) (i x y : Fin (2*N))
    (hK : K.card + 2 = N) (hi : i ∉ K) (hq : next i ∉ K) (hx : x ∉ K) (hy : y ∉ K)
    (hix : i ≠ x) (hiy : i ≠ y) (hqx : next i ≠ x) (hqy : next i ≠ y) (hxy : x ≠ y)
    (hzero : TP.maxMinor X (insert i (insert (next i) K)) = 0 ∨
      TP.maxMinor X (insert x (insert y K)) = 0) :
    TP.maxMinor X (insert (next i) (insert x K)) * TP.maxMinor X (insert i (insert y K)) =
      TP.maxMinor X (insert i (insert x K)) * TP.maxMinor X (insert (next i) (insert y K)) := by
  have h := OG.plucker_three_term X K i (next i) x y hK hi hq hx hy
    (next_ne i).symm hix hiy hqx hqy hxy
  have hz : orientedMinor X K i (next i) * orientedMinor X K x y = 0 := by
    rcases hzero with hz | hz <;> simp [orientedMinor,hz]
  rw [hz,zero_sub] at h
  have he : orientedMinor X K i y * orientedMinor X K (next i) x =
      orientedMinor X K i x * orientedMinor X K (next i) y := by linear_combination h
  have hs : (pairSign K i x : R) * (pairSign K (next i) y : R) =
      (pairSign K i y : R) * (pairSign K (next i) x : R) := by
    simpa only [Int.cast_mul] using congrArg (Int.cast : ℤ → R)
      (adjacent_pair_signs K i x y hix.symm hqx.symm hiy.symm hqy.symm)
  unfold orientedMinor at he
  have hu : ((pairSign K i x : R) * (pairSign K (next i) y : R)) *
      ((pairSign K i x : R) * (pairSign K (next i) y : R)) = 1 := by
    calc
      _ = ((pairSign K i x : R) * (pairSign K i x : R)) *
          ((pairSign K (next i) y : R) * (pairSign K (next i) y : R)) := by ring
      _ = 1 := by rw [pairSign_square,pairSign_square]; simp
  have he' : ((pairSign K i x : R) * (pairSign K (next i) y : R)) *
      (TP.maxMinor X (insert (next i) (insert x K)) * TP.maxMinor X (insert i (insert y K))) =
      ((pairSign K i x : R) * (pairSign K (next i) y : R)) *
      (TP.maxMinor X (insert i (insert x K)) * TP.maxMinor X (insert (next i) (insert y K))) := by
    calc
      _ = ((pairSign K i y : R) * TP.maxMinor X (insert i (insert y K))) *
          ((pairSign K (next i) x : R) * TP.maxMinor X (insert (next i) (insert x K))) := by rw [hs]; ring
      _ = _ := by rw [he]; ring
  have hh := congrArg (fun z => ((pairSign K i x : R) * (pairSign K (next i) y : R)) * z) he'
  simpa only [← mul_assoc,hu,one_mul] using hh

end OG.L1
