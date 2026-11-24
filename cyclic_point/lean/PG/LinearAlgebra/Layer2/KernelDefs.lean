/- SPDX-License-Identifier: Apache-2.0
Finite real coordinate conventions for the symmetric Perron theorem. -/
module
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Data.Real.Basic
@[expose] public section
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {ι : Type*} [Fintype ι]
def normSq (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2
def quadratic (H : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, H i j * x i * x j
def Eigen (H : Matrix ι ι ℝ) (L : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, ∑ j, H i j * x j = L * x i
def Nonnegative (H : Matrix ι ι ℝ) : Prop := ∀ i j, 0 ≤ H i j
def Positive (x : ι → ℝ) : Prop := ∀ i, 0 < x i
def adjacency (H : Matrix ι ι ℝ) (i j : ι) : Prop := i ≠ j ∧ 0 < H i j
def Connected (H : Matrix ι ι ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (adjacency H) i j
/-- A value attained on the Euclidean unit sphere, with its homogeneous global bound. -/
def RayleighMaximum (H : Matrix ι ι ℝ) (L : ℝ) : Prop :=
  (∃ u, normSq u = 1 ∧ quadratic H u = L) ∧
  ∀ x, quadratic H x ≤ L * normSq x
def absVec (x : ι → ℝ) : ι → ℝ := fun i => |x i|
def energy (H : Matrix ι ι ℝ) (v x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, H i j * v i * v j * (x i / v i - x j / v j)^2
end PG.LinearAlgebra
