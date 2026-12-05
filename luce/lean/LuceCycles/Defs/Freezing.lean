-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Displacement

open MeasureTheory
open scoped BigOperators

namespace LuceCycles

/-- Proposition 11.4. The deterministic frozen limits in the two arrangements. -/
def frozenPermutation (n : ℕ) (arr : Arrangement) : Equiv.Perm (Fin n) :=
  match arr with
  | .fastFirst => 1
  | .fastLast => Fin.revPerm

/-- Proposition 11.4(a). The sum of inversion probabilities at all gaps. -/
noncomputable def freezingErrorSum (n : ℕ) (d : ℝ) : ℝ :=
  ∑ h ∈ Finset.Ico 1 n, ((n : ℝ) - h) / (1 + Real.exp (d * h))

/-- Proposition 11.4(d). The q-factorial, with factors of lengths 1 through n. -/
noncomputable def qFactorial (n : ℕ) (q : ℝ) : ℝ :=
  ∏ m ∈ Finset.range n, ∑ j ∈ Finset.range (m + 1), q ^ j

/-- Proposition 11.4(d). The exact freezing product, with powers 1 through n. -/
noncomputable def freezingProduct (n : ℕ) (q : ℝ) : ℝ :=
  ∏ m ∈ Finset.range n, (1 - q) / (1 - q ^ (m + 1))

/-- Proposition 11.4(d). The largest adjacent decrease of the log noise,
with zero included also when n is one. -/
noncomputable def freezingThreshold {n : ℕ} (E : Clocks (n + 1)) : ℝ :=
  (insert 0 (Finset.univ.image fun i : Fin n =>
    Real.log (E i.castSucc) - Real.log (E i.succ))).max' (by simp)

/-- Proposition 11.4(d). The standard Gumbel cumulative distribution function. -/
noncomputable def standardGumbelCDF (x : ℝ) : ℝ :=
  Real.exp (-Real.exp (-x))

end LuceCycles
