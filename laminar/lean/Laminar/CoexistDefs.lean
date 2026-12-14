/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeDefs

/-! # Laminar, layer 6 (batch 2c): definitions (to be frozen in `Laminar/CoexistDefs.lean`)

Two sections at once and paths between realizations (the paper's `prop:coexist`, the geometric half of
`prop:twosections` and the path clause of `prop:realizations`(a); LTC-25, LTC-31, LTC-21). The labelled tiles of a
stacked fill by tetrahedra are fixed and the configuration in `ℝ³` varies. Labels are zero-based. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- A fill allows two sections at once: some realization separates two balanced colourings that are neither equal nor
exchanged. -/
def TwoSections (K : Finset (Finset (Fin n))) : Prop :=
  ∃ X : Config n 3, Realizes X K ∧ ∃ c₁ c₂ : Fin n → Bool, Balanced K c₁ ∧ Balanced K c₂ ∧ c₂ ≠ c₁ ∧
    c₂ ≠ (fun i => !c₁ i) ∧ Separable X c₁ ∧ Separable X c₂

/-- The fill persists from `X` to `Y`: every tile, and every hull facet (a face in exactly one tile) together with each
label off it, keeps the sign of its orientation. Other quadruples may change sign or vanish. -/
def FillPersists (K : Finset (Finset (Fin n))) (X Y : Config n 3) : Prop :=
  (∀ a b c d : Fin n, ({a, b, c, d} : Finset (Fin n)) ∈ K →
      SignType.sign (orient Y ![a, b, c, d]) = SignType.sign (orient X ![a, b, c, d])) ∧
    ∀ a b c d : Fin n, ({a, b, c} : Finset (Fin n)).card = 3 →
      (∃! T, T ∈ K ∧ ({a, b, c} : Finset (Fin n)) ⊆ T) → d ∉ ({a, b, c} : Finset (Fin n)) →
      SignType.sign (orient Y ![a, b, c, d]) = SignType.sign (orient X ![a, b, c, d])

end Laminar

