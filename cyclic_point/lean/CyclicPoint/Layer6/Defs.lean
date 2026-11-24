/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6
def ones (n : ℕ) : Fin n → ℝ := fun _ => 1
/-- Karp's matrix, `eq:fourier-karp-rows`. Even k: rows 2r, 2r+1 are cos, sin of (r+1/2)θ_j.
    Odd k: row 0 is 1; rows 2r+1, 2r+2 are cos, sin of (r+1)θ_j. -/
def karp (k n : ℕ) : Matrix (Fin k) (Fin n) ℝ := fun a j =>
  if k % 2 = 0 then
    (if a.val % 2 = 0 then Real.cos else Real.sin)
      ((((a.val / 2 : ℕ) : ℝ) + 1/2) * (2 * Real.pi * (j.val : ℝ) / n))
  else if a.val = 0 then 1
  else (if a.val % 2 = 1 then Real.cos else Real.sin)
      (((((a.val - 1) / 2 : ℕ) : ℝ) + 1) * (2 * Real.pi * (j.val : ℝ) / n))
/-- PP-1's value; empty products are 1. -/
def cyclicValue (k n : ℕ) : ℝ :=
  if k % 2 = 0 then ∏ r ∈ Finset.range (k / 2), Real.cot ((2 * (r : ℝ) + 1) * Real.pi / (2 * n)) ^ 2
  else (n : ℝ) * ∏ r ∈ Finset.range (k / 2), Real.cot (((r : ℝ) + 1) * Real.pi / n) ^ 2
def evenPairs (n : ℕ) : ℕ → ℝ := fun a => Real.cot ((2 * (a : ℝ) + 1) * Real.pi / (2 * n))
def oddPairs (n : ℕ) : ℕ → ℝ := fun a => Real.cot (((a : ℝ) + 1) * Real.pi / n)
/-- Columns 2a, 2a+1: √(2/n) cos, sin of (a+1/2)θ_j. For odd n the last column is the zero mode (-1)^j/√n. -/
def evenFourier (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun j c =>
  if n % 2 = 1 ∧ c.val + 1 = n then (-1 : ℝ) ^ j.val / Real.sqrt n
  else Real.sqrt (2 / n) * (if c.val % 2 = 0 then Real.cos else Real.sin)
    ((((c.val / 2 : ℕ) : ℝ) + 1/2) * (2 * Real.pi * (j.val : ℝ) / n))
/-- Columns 2a, 2a+1: √(2/n) cos, sin of (a+1)θ_j. For even n the last column is the zero mode (-1)^j/√n. -/
def oddFourier (n : ℕ) : Matrix (Fin n) (Fin (n-1)) ℝ := fun j c =>
  if n % 2 = 0 ∧ c.val + 2 = n then (-1 : ℝ) ^ j.val / Real.sqrt n
  else Real.sqrt (2 / n) * (if c.val % 2 = 0 then Real.cos else Real.sin)
    ((((c.val / 2 : ℕ) : ℝ) + 1) * (2 * Real.pi * (j.val : ℝ) / n))
/-- `lem:fourier-minors`: 2^(M−m) ∏_{a<b} sin(π(i_b − i_a)/n), with M = k(k−1)/2 and m = k/2. -/
def karpMinorValue (n k : ℕ) (I : Bases n k) : ℝ :=
  (2 : ℝ) ^ (k * (k - 1) / 2 - k / 2) *
    ∏ a : Fin k, ∏ b : Fin k, if a < b then
      Real.sin (Real.pi * (((TP.index I b : ℕ) : ℝ) - ((TP.index I a : ℕ) : ℝ)) / n) else 1
end CyclicPoint.Layer6
