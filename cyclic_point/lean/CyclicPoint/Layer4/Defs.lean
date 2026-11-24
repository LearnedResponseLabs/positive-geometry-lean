/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.PfaffianDefs
import CyclicPoint.Layer1.Defs
import Mathlib.Logic.Equiv.Fin.Basic
noncomputable section
namespace CyclicPoint.Layer4
/-- The star is first; the remaining coordinates retain their increasing order. -/
def starIndex (m : ℕ) : Fin (2*(m+1)) ≃ Option (Fin (2*m+1)) :=
  (finCongr (by omega)).trans (finSuccEquiv (2*m+1))
end CyclicPoint.Layer4
