/- SPDX-License-Identifier: Apache-2.0
Separately frozen stretch targets, after completion of the ten core targets. -/
import PG.LinearAlgebra.Layer2.Defs
import CyclicPoint.Layer1.Defs
noncomputable section
open scoped BigOperators
open PG.LinearAlgebra
namespace CyclicPoint.Layer2
variable {n r k : ℕ}
theorem oddContractedSymmetric (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) (hk : Even k) (g : Fin n → ℝ) :
    (Layer1.contracted (k:=k) M g).IsSymm := by sorry

theorem evenCompoundPerron (he : Even r) (hr : 0 < r) (hrn : r < n)
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ (L : ℝ) (v : Bases n r → ℝ), RayleighMaximum (Layer1.compound (r:=r) (weightedSign s)) L ∧
      Positive v ∧ normSq v = 1 ∧ Eigen (Layer1.compound (weightedSign s)) L v ∧
      (∀ w, Eigen (Layer1.compound (weightedSign s)) L w ↔ ∃ c : ℝ, w = c • v) := by sorry

theorem oddContractedPerron (hk : Even k) (hkn : k+1 < n)
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ (L : ℝ) (v : Bases n (k+1) → ℝ), RayleighMaximum (Layer1.contracted (k:=k) (weightedSign s) s) L ∧
      Positive v ∧ normSq v = 1 ∧ Eigen (Layer1.contracted (weightedSign s) s) L v ∧
      (∀ w, Eigen (Layer1.contracted (weightedSign s) s) L w ↔ ∃ c : ℝ, w = c • v) := by sorry
end CyclicPoint.Layer2
