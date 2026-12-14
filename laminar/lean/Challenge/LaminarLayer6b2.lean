/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeDefs

/-! # Laminar, layer 6 (batch 2b): the frozen statements (to be frozen in `Challenge/LaminarLayer6b2.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-! ## Existence (`prop:realizations`(a), LTC-21) -/

/-- Every abstract stacked fill by tetrahedra is the stacking triangulation of a configuration in general position in
`ℝ³`. -/
theorem tetStack_realizable {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K) :
    ∃ X : Config n 3, Realizes X K := by
  sorry

/-- **`prop:realizations`(a), existence (LTC-21).** Every balanced colouring of a stacked fill is separable in some
realization with the same tiles. -/
theorem exists_realization_separable {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K)
    {c : Fin n → Bool} (hc : Balanced K c) :
    ∃ X : Config n 3, Realizes X K ∧ Separable X c := by
  sorry

/-! ## The spine converse (`prop:realizations`(b), LTC-22) -/

/-- **`prop:realizations`(b) (LTC-22).** A balanced colouring is separable in every realization with the same tiles
iff it is the colouring of a spine. -/
theorem separable_forall_iff_spineColouring {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K)
    {c : Fin n → Bool} (hc : Balanced K c) :
    (∀ X : Config n 3, Realizes X K → Separable X c) ↔ SpineColouring K c := by
  sorry

/-! ## Realizations without a section (`prop:realizations`(c), LTC-23) -/

/-- **`prop:realizations`(c) (LTC-23).** A stacked fill has a realization in which no balanced colouring is separable
iff it has no spine. -/
theorem exists_realization_blocking_iff {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K) :
    (∃ X : Config n 3, Realizes X K ∧ ∀ c : Fin n → Bool, Balanced K c → ¬ Separable X c) ↔
      ¬ ∃ a b : Fin n, IsSpine K a b := by
  sorry

end Laminar
