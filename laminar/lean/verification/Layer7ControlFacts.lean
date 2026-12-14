/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PosSecHamiltonian
import Laminar.PosSecSymmetry
import Laminar.PosSecPlane
import Laminar.StackFixtureProofs

noncomputable section
open scoped Matrix
namespace Laminar.Layer7Controls

/-- K9: dropping the six-point lower bound leaves an extra common label. -/
theorem K9 : (∀ T ∈ positiveTiles 1, (2 : Fin 5) ∈ T) ∧
    ¬ ((2 : Fin 5) = 0 ∨ (2 : Fin 5) = Fin.last 4) := by
  constructor
  · exact (positive_tiles_inter_five 2).mpr (Or.inr (Or.inl rfl))
  · decide

/-- K10: the shared triangle is strictly larger than the proposed two-label spine. -/
theorem K10 : (2 : Fin 5) ∈ ({0, 2, 4} : Finset (Fin 5)) ∧
    (2 : Fin 5) ∉ ({0, 4} : Finset (Fin 5)) := by decide

def fill10 : Finset (Finset (Fin 10)) :=
  {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {0, 2, 3, 6},
    {1, 2, 3, 7}, {0, 1, 4, 8}, {0, 2, 4, 9}}

def graph10 : SimpleGraph (Fin 10) where
  Adj a b := a ≠ b ∧ ∃ T ∈ fill10, a ∈ T ∧ b ∈ T
  symm := ⟨by rintro a b ⟨hne, T, hT, ha, hb⟩; exact ⟨hne.symm, T, hT, hb, ha⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

lemma edge10 (a b : Fin 10) (T : Finset (Fin 10)) (hne : a ≠ b)
    (hT : T ∈ fill10) (ha : a ∈ T) (hb : b ∈ T) : graph10.Adj a b :=
  ⟨hne, T, hT, ha, hb⟩

/-- The cycle 0,5,1,7,3,6,2,9,4,8,0 in the ten-point fill. -/
def cycle10 : graph10.Walk 0 0 :=
  .cons (edge10 0 5 {0,1,3,5} (by decide) (by decide) (by decide) (by decide)) (
  .cons (edge10 5 1 {0,1,3,5} (by decide) (by decide) (by decide) (by decide)) (
  .cons (edge10 1 7 {1,2,3,7} (by decide) (by decide) (by decide) (by decide)) (
  .cons (edge10 7 3 {1,2,3,7} (by decide) (by decide) (by decide) (by decide)) (
  .cons (edge10 3 6 {0,2,3,6} (by decide) (by decide) (by decide) (by decide)) (
  .cons (edge10 6 2 {0,2,3,6} (by decide) (by decide) (by decide) (by decide)) (
  .cons (edge10 2 9 {0,2,4,9} (by decide) (by decide) (by decide) (by decide)) (
  .cons (edge10 9 4 {0,2,4,9} (by decide) (by decide) (by decide) (by decide)) (
  .cons (edge10 4 8 {0,1,4,8} (by decide) (by decide) (by decide) (by decide)) (
  .cons (edge10 8 0 {0,1,4,8} (by decide) (by decide) (by decide) (by decide)) (
  .nil))))))))))

theorem cycle10_hamiltonian : cycle10.IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨by decide⟩, ?_, by decide⟩
  intro he
  cases he

lemma fill10_stack : TetStack Finset.univ fill10 := by
  have h0 : TetStack ({0, 1, 2, 3} : Finset (Fin 10)) {{0, 1, 2, 3}} := .tile (by decide)
  have h1 := TetStack.stack (p := (4 : Fin 10)) (F := {0, 1, 2}) h0 (by decide) (by decide) (by
    refine ⟨{0, 1, 2, 3}, ⟨by decide, by decide⟩, ?_⟩
    rintro T ⟨hT, hF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl <;> first | rfl | exact absurd hF (by decide))
  have h2 := TetStack.stack (p := (5 : Fin 10)) (F := {0, 1, 3}) h1 (by decide) (by decide) (by
    refine ⟨{0, 1, 2, 3}, ⟨by decide, by decide⟩, ?_⟩
    rintro T ⟨hT, hF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl <;> first | rfl | exact absurd hF (by decide))
  have h3 := TetStack.stack (p := (6 : Fin 10)) (F := {0, 2, 3}) h2 (by decide) (by decide) (by
    refine ⟨{0, 1, 2, 3}, ⟨by decide, by decide⟩, ?_⟩
    rintro T ⟨hT, hF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl <;> first | rfl | exact absurd hF (by decide))
  have h4 := TetStack.stack (p := (7 : Fin 10)) (F := {1, 2, 3}) h3 (by decide) (by decide) (by
    refine ⟨{0, 1, 2, 3}, ⟨by decide, by decide⟩, ?_⟩
    rintro T ⟨hT, hF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hF (by decide))
  have h5 := TetStack.stack (p := (8 : Fin 10)) (F := {0, 1, 4}) h4 (by decide) (by decide) (by
    refine ⟨{4, 0, 1, 2}, ⟨by decide, by decide⟩, ?_⟩
    rintro T ⟨hT, hF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hF (by decide))
  have h6 := TetStack.stack (p := (9 : Fin 10)) (F := {0, 2, 4}) h5 (by decide) (by decide) (by
    refine ⟨{4, 0, 1, 2}, ⟨by decide, by decide⟩, ?_⟩
    rintro T ⟨hT, hF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hF (by decide))
  convert h6 using 1 <;> decide

/-- K13: deleting the last stacked point permits a Hamiltonian cycle in a realized hull graph. -/
theorem K13 : ∃ X : Config 10 3, Realizes X fill10 ∧
    ∃ a : Fin 10, ∃ p : (hullGraph X).Walk a a, p.IsHamiltonianCycle := by
  obtain ⟨X, hX⟩ := tetStack_realizable fill10_stack
  refine ⟨X, hX, ?_⟩
  have he : hullGraph X = graph10 := by
    ext u v
    exact stacking_graph X (by omega) hX.1 hX.2 u v
  rw [he]
  exact ⟨0, cycle10, cycle10_hamiltonian⟩

/-- K17: moving the base point from the first row to the last reverses the determinant sign. -/
theorem K17 :
    det4 (![0, 0, 0] : Fin 3 → ℝ) ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] = 1 ∧
    det4 (![1, 0, 0] : Fin 3 → ℝ) ![0, 1, 0] ![0, 0, 1] ![0, 0, 0] = -1 := by
  norm_num [det4_eq_det3, det3, detR, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

def moment5 : Config 5 3 := fun i => Fixtures.moment6 (Fin.castSucc i)
def odd5 : Fin 5 → Bool := fun i => i.val % 2 == 1

lemma moment5_positive : AllPositive moment5 := by
  intro s hs
  exact StackFixtures.moment6_positive (fun i => Fin.castSucc (s i))
    (fun i j hij => hs hij)

lemma moment5_circuit : circuitCoeff moment5 id = ![12, -48, 72, -48, 12] :=
  Fixtures.moment6_circuit

/-- K4: positivity alone does not make the colouring on labels 1 and 3 separable. -/
theorem K4 : AllPositive moment5 ∧ ¬ Separable moment5 odd5 := by
  refine ⟨moment5_positive, ?_⟩
  apply not_separable_of_circuit moment5 odd5 id
  right
  intro i
  rw [moment5_circuit]
  fin_cases i <;> norm_num [odd5, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

end Laminar.Layer7Controls
