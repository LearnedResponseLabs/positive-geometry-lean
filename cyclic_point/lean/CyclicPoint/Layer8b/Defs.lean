/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b

/-- The orthogonal projection onto the complement of a unit vector `u`. -/
def perpProj {N : ℕ} (u : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ := 1 - Matrix.vecMulVec u u

/-- `α` is a form on the orthogonal complement of the unit vector `u`: its value ignores components along `u`. -/
def OnPerp {N d : ℕ} (u : Fin N → ℝ) (α : Bases N d → ℝ) : Prop :=
  ∀ Z : Matrix (Fin d) (Fin N) ℝ, formEval α Z = formEval α (Z * perpProj u)

/-- `c` is the comass of `α` on the orthogonal complement of `v`: the sharp bound on planes inside it,
attained by one of them. -/
def IsComassPerp {N d : ℕ} (v : Fin N → ℝ) (α : Bases N d → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧
  (∀ Z : Matrix (Fin d) (Fin N) ℝ, Z.mulVec v = 0 →
    (formEval α Z)^2 ≤ c^2 * (Z * Z.transpose).det) ∧
  ∃ Z : Matrix (Fin d) (Fin N) ℝ, Z.mulVec v = 0 ∧ FullRowRank Z ∧
    (formEval α Z)^2 = c^2 * (Z * Z.transpose).det

/-- A `(d+1)`-subset with its `i`-th smallest element removed. -/
def eraseAt {N d : ℕ} (J : Bases N (d+1)) (i : Fin (d+1)) : Bases N d :=
  ⟨J.1.erase (TP.index J i), by
    rw [Finset.card_erase_of_mem (show TP.index J i ∈ J.1 from (J.1.orderIsoOfFin J.2 i).2), J.2,
      Nat.add_sub_cancel]⟩

/-- The wedge `η ∧ α` of a one-form and a `d`-form, by Laplace expansion along `η`. -/
def wedgeOne {N d : ℕ} (η : Fin N → ℝ) (α : Bases N d → ℝ) : Bases N (d+1) → ℝ :=
  fun J => ∑ i : Fin (d+1), (-1 : ℝ) ^ (i : ℕ) * η (TP.index J i) * α (eraseAt J i)

/-- The all-ones `k`-form Φ_k: coefficient 1 on every `k`-subset. -/
def allOnes (N k : ℕ) : Bases N k → ℝ := fun _ => 1

/-- The restriction of a form to the column space of `S` (its pullback along `S`). -/
def pullback {N d k : ℕ} (α : Bases N k → ℝ) (S : Matrix (Fin N) (Fin d) ℝ) : Bases d k → ℝ :=
  fun I => formEval α (S.submatrix id (TP.index I)).transpose

end CyclicPoint.Layer8b
