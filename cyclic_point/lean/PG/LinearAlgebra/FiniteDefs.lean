/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public section
noncomputable section
open scoped BigOperators
namespace PG
variable {ι : Type*}
def total (F : Finset ι) (p : ι → ℝ) : ℝ := ∑ i ∈ F, p i
def squares (F : Finset ι) (p : ι → ℝ) : ℝ := ∑ i ∈ F, p i ^ 2
def mean (F : Finset ι) (p : ι → ℝ) : ℝ := total F p / F.card
def participation (F : Finset ι) (p : ι → ℝ) : ℝ := (total F p)^2 / squares F p
def ConstantOn (F : Finset ι) (p : ι → ℝ) : Prop := ∃ c : ℝ, ∀ i ∈ F, p i = c
end PG
