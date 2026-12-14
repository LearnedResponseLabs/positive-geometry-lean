/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar
import Laminar.FixtureProofs

/-! # Layer 6, batch 4: kernel-checked negative controls

* `K11` drops `Realizes`: seven integer points labelled as a book of five pages, with `a = 0`, `b = 1`, `y i = i + 2`.
  The pairs `(i, k) = (0, 1)` and `(1, 2)` have `[a y_i y_k b] = -248` and `110`, so the conclusion of
  `book_pages_angular` fails.

The other controls of this batch (K1 to K10) are exact finite computations made outside this library. -/

namespace Laminar.Layer6b4Controls

open Laminar

/-- Seven random integer points. -/
def X11 : Config 7 3 :=
  ![![0, 5, -5], ![9, 4, -2], ![-8, 2, -8], ![-9, 5, -1], ![-5, 3, -1], ![5, 8, -1], ![-5, 5, -6]]

/-- The pages `y i = i + 2`. -/
def y11 (i : ℕ) : Fin 7 := Fin.ofNat 7 (i + 2)

lemma y11_val {i : ℕ} (hi : i < 5) : (y11 i).val = i + 2 := by
  simp only [y11, Fin.val_ofNat]; omega

/-- **K11.** Without `Realizes`, the conclusion of `book_pages_angular` fails. -/
theorem K11 : ∃ (X : Config 7 3) (a b : Fin 7) (y : ℕ → Fin 7) (m : ℕ), a ≠ b ∧ 2 ≤ m ∧
    (∀ i < m, ∀ j < m, y i = y j → i = j) ∧ (∀ i < m, y i ≠ a ∧ y i ≠ b) ∧
    ¬ (∀ i k i' k', i < k → k < m → i' < k' → k' < m →
      0 < orient X ![a, y i, y k, b] * orient X ![a, y i', y k', b]) := by
  refine ⟨X11, 0, 1, y11, 5, by decide, by norm_num, ?_, ?_, ?_⟩
  · intro i hi j hj h
    have := congrArg Fin.val h
    rw [y11_val hi, y11_val hj] at this
    omega
  · intro i hi
    constructor <;> intro h <;> have := congrArg Fin.val h <;> rw [y11_val hi] at this <;> simp at this
  · intro h
    have := h 0 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have e1 : y11 0 = 2 := rfl
    have e2 : y11 1 = 3 := rfl
    have e3 : y11 2 = 4 := rfl
    rw [e1, e2, e3] at this
    simp [Fixtures.orient_three, X11] at this
    norm_num at this

end Laminar.Layer6b4Controls
