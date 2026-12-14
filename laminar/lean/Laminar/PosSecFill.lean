/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PosSecDefs
import Laminar.RealizeSeparable

noncomputable section
namespace Laminar

theorem fill11_tetStack : TetStack Finset.univ fill11 := by
  have h0 : TetStack ({0, 1, 2, 3} : Finset (Fin 11)) {{0, 1, 2, 3}} := .tile (by decide)
  have h1 := TetStack.stack (p := (4 : Fin 11)) (F := {0, 1, 2}) h0 (by decide) (by decide) (by
    refine ⟨{0, 1, 2, 3}, ⟨by decide, by decide⟩, ?_⟩
    rintro T ⟨hT, hF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl <;> first | rfl | exact absurd hF (by decide))
  have h2 := TetStack.stack (p := (5 : Fin 11)) (F := {0, 1, 3}) h1 (by decide) (by decide) (by
    refine ⟨{0, 1, 2, 3}, ⟨by decide, by decide⟩, ?_⟩
    rintro T ⟨hT, hF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl <;> first | rfl | exact absurd hF (by decide))
  have h3 := TetStack.stack (p := (6 : Fin 11)) (F := {0, 2, 3}) h2 (by decide) (by decide) (by
    refine ⟨{0, 1, 2, 3}, ⟨by decide, by decide⟩, ?_⟩
    rintro T ⟨hT, hF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl <;> first | rfl | exact absurd hF (by decide))
  have h4 := TetStack.stack (p := (7 : Fin 11)) (F := {1, 2, 3}) h3 (by decide) (by decide) (by
    refine ⟨{0, 1, 2, 3}, ⟨by decide, by decide⟩, ?_⟩
    rintro T ⟨hT, hF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hF (by decide))
  have h5 := TetStack.stack (p := (8 : Fin 11)) (F := {0, 1, 4}) h4 (by decide) (by decide) (by
    refine ⟨{4, 0, 1, 2}, ⟨by decide, by decide⟩, ?_⟩
    rintro T ⟨hT, hF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hF (by decide))
  have h6 := TetStack.stack (p := (9 : Fin 11)) (F := {0, 2, 4}) h5 (by decide) (by decide) (by
    refine ⟨{4, 0, 1, 2}, ⟨by decide, by decide⟩, ?_⟩
    rintro T ⟨hT, hF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hF (by decide))
  have h7 := TetStack.stack (p := (10 : Fin 11)) (F := {1, 2, 4}) h6 (by decide) (by decide) (by
    refine ⟨{4, 0, 1, 2}, ⟨by decide, by decide⟩, ?_⟩
    rintro T ⟨hT, hF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hF (by decide))
  convert h7 using 1 <;> decide

theorem fill11_separable (c : Fin 11 → Bool) (hc : Balanced fill11 c) :
    ∃ X : Config 11 3, Realizes X fill11 ∧ Separable X c := by
  exact exists_realization_separable fill11_tetStack hc

end Laminar
