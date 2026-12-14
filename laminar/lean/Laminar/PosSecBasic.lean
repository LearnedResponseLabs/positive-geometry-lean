/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PosSecDefs
import Laminar.PositiveGeometry
import Laminar.CornerBasic

noncomputable section
open scoped Matrix
namespace Laminar

theorem positive_tiles_inter_five (x : Fin 5) :
    (∀ T ∈ positiveTiles 1, x ∈ T) ↔ x = 0 ∨ x = 2 ∨ x = 4 := by
  revert x
  decide

theorem positive_tiles_inter {m : ℕ} (hm : 2 ≤ m) (x : Fin (m + 4)) :
    (∀ T ∈ positiveTiles m, x ∈ T) ↔ x = 0 ∨ x = Fin.last (m + 3) := by
  constructor
  · intro h
    have h0 := h _ (Finset.mem_image.mpr ⟨(⟨0, by omega⟩ : Fin (m + 1)), Finset.mem_univ _, rfl⟩)
    have h2 := h _ (Finset.mem_image.mpr ⟨(⟨2, by omega⟩ : Fin (m + 1)), Finset.mem_univ _, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero,
      Fin.val_last] at h0 h2 ⊢
    omega
  · intro hx T hT
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT
    rcases hx with rfl | rfl <;> simp

theorem zigzag_rule_pos {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X) (x y : Fin (m + 4))
    (hx : 0 < (x : ℕ)) (hxy : (y : ℕ) = x + 1) (hy : (y : ℕ) < m + 3) :
    0 < Matrix.det (Matrix.of ![X (Fin.last (m + 3)) - X 0, X x - X 0, X y - X 0]) := by
  have h := positive_orient_ordered X hpos (a := 0) (b := x) (c := y)
    (d := Fin.last (m + 3)) hx (by change (x : ℕ) < (y : ℕ); omega) hy
  rw [orient_move_last_three, orient_eq_det3] at h
  convert h using 1 <;> simp [Matrix.det_fin_three, det3, detR] <;> ring

end Laminar
