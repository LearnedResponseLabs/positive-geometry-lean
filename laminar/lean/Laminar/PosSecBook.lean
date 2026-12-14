/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PosSecBasic
import Laminar.PositiveFill
import Laminar.BookCount

noncomputable section
open scoped Matrix
namespace Laminar

def posSecPage (m i : ℕ) : Fin (m + 4) :=
  ⟨min (i + 1) (m + 3), by omega⟩

lemma posSecPage_val {m i : ℕ} (hi : i < m + 2) : (posSecPage m i).val = i + 1 := by
  simp [posSecPage, Nat.min_eq_left (by omega : i + 1 ≤ m + 3)]

lemma posSec_bookTiles (m : ℕ) :
    positiveTiles m = bookTiles 0 (Fin.last (m + 3)) (posSecPage m) (m + 2) := by
  ext T
  rw [mem_bookTiles (by omega)]
  constructor
  · intro h
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
    refine ⟨j.val, by omega, ?_⟩
    have he1 : posSecPage m j.val = ⟨j.val + 1, by omega⟩ :=
      Fin.ext (posSecPage_val (by omega))
    have he2 : posSecPage m (j.val + 1) = ⟨j.val + 2, by omega⟩ :=
      Fin.ext (posSecPage_val (by omega))
    rw [he1, he2]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rintro ⟨j, hj, rfl⟩
    refine Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, ?_⟩
    have he1 : posSecPage m j = ⟨j + 1, by omega⟩ :=
      Fin.ext (posSecPage_val (by omega))
    have he2 : posSecPage m (j + 1) = ⟨j + 2, by omega⟩ :=
      Fin.ext (posSecPage_val (by omega))
    rw [he1, he2]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

lemma posSec_data {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X) :
    BookData X 0 (Fin.last (m + 3)) (posSecPage m) (m + 2) := by
  refine ⟨?_, ?_, by omega, ?_, ?_⟩
  · rw [← posSec_bookTiles]
    exact ⟨allPositive_gp X (by omega) hpos, positive_stacking X hpos⟩
  · intro h
    have := congrArg Fin.val h
    simp at this
  · intro i hi j hj he
    have he := congrArg Fin.val he
    rw [posSecPage_val hi, posSecPage_val hj] at he
    omega
  · intro i hi
    constructor <;> intro he <;> have he := congrArg Fin.val he <;>
      rw [posSecPage_val hi] at he <;> simp only [Fin.val_zero, Fin.val_last] at he <;> omega

lemma posSec_ordered {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X)
    {i k : ℕ} (hik : i < k) (hk : k < m + 2) :
    0 < orient X ![0, posSecPage m i, posSecPage m k, Fin.last (m + 3)] := by
  apply positive_orient_ordered X hpos
  all_goals
    change _ < (_ : ℕ)
    simp only [Fin.val_zero, Fin.val_last, posSecPage_val (by omega : i < m + 2),
      posSecPage_val hk]
    omega

lemma posSec_bookSign {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X) :
    bookSign X 0 (Fin.last (m + 3)) (posSecPage m) = 1 := by
  have hp := posSec_ordered X hpos (i := 0) (k := 1) (by omega) (by omega)
  simp [bookSign, hp, ne_of_gt hp, not_lt.mpr (le_of_lt hp)]

lemma posSec_crossing_increasing {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X)
    (i : ℕ) (hi : i + 3 < m + 2) :
    bookT X 0 (Fin.last (m + 3)) (posSecPage m) i <
      bookT X 0 (Fin.last (m + 3)) (posSecPage m) (i + 1) := by
  have hD := posSec_data X hpos
  have hs := book_crossing_order X hD.real hD.hab hD.hm hD.inj hD.ne i hi
  have h1 := posSec_ordered X hpos (i := i + 1) (k := i + 2) (by omega) (by omega)
  rw [← orient_rot X 0 (Fin.last (m + 3))] at h1
  have h2 : 0 < orient X ![posSecPage m i, posSecPage m (i + 1),
      posSecPage m (i + 2), posSecPage m (i + 3)] := by
    apply positive_orient_ordered X hpos
    all_goals
      change _ < (_ : ℕ)
      simp only [posSecPage_val (by omega : i < m + 2),
        posSecPage_val (by omega : i + 1 < m + 2),
        posSecPage_val (by omega : i + 2 < m + 2), posSecPage_val hi]
      omega
  rw [sign_pos h1, sign_pos h2] at hs
  have : 0 < bookT X 0 (Fin.last (m + 3)) (posSecPage m) (i + 1) -
      bookT X 0 (Fin.last (m + 3)) (posSecPage m) i := by
    exact sign_eq_one_iff.mp (by simpa using hs)
  linarith

end Laminar
