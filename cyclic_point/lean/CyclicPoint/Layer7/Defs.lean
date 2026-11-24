/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5
namespace CyclicPoint.Layer7
def esymm {q : ℕ} (d : Fin q → ℝ) (j : ℕ) : ℝ :=
  ∑ J ∈ Finset.univ.powersetCard j, ∏ a ∈ J, d a
def evenCharpoly {q : ℕ} (d : Fin q → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (q+1), if j % 2 = 0 then Polynomial.C (esymm d j) * Polynomial.X^(q-j) else 0
def rankTwoPoly {q : ℕ} (d : Fin q → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (q+1), if j % 2 = 0 then
    Polynomial.C ((-1 : ℝ)^(j/2) * esymm d j) * Polynomial.X^((q-j)/2) else 0
def squaredWeights {q : ℕ} (s : Fin q → ℝ) : Fin q → ℝ := fun a => s a ^ 2
def sizes {n q : ℕ} (D : OrderedBlocks n q) : Fin q → ℝ := fun a => (blockSize D a : ℝ)
def oddCharpoly {q : ℕ} (d : Fin q → ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (q+1), if i % 2 = 1 then Polynomial.C (esymm d i / esymm d 1) * Polynomial.X^(q+1-i) else 0
end CyclicPoint.Layer7
