/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeDefs
import Laminar.ColourBridge
import Laminar.DiskCombinatorics

noncomputable section
namespace Laminar.Layer6b2Controls
open Laminar

def octaTiles : Finset (Finset (Fin 6)) := {{0,5,1,2},{0,5,2,3},{0,5,3,4},{0,5,4,1}}
def octaColour : Fin 6 → Bool := fun i => decide (i = 0 ∨ i = 1 ∨ i = 3)

theorem c1_balanced : Balanced octaTiles octaColour := by
  unfold Balanced octaTiles octaColour
  decide +kernel

theorem c1_not_spineColouring : ¬ SpineColouring octaTiles octaColour := by
  unfold SpineColouring IsSpine octaTiles octaColour
  decide +kernel

theorem c1_no_realization : ¬ ∃ X : Config 6 3, Realizes X octaTiles := by
  rintro ⟨X, hX⟩
  have hc := tetStack_card (tetStack_of_stacking X hX.1 hX.2)
  have hfour : octaTiles.card = 4 := by decide +kernel
  omega

theorem c1_no_separable_realization : ¬ ∃ X : Config 6 3, Realizes X octaTiles ∧ Separable X octaColour := by
  rintro ⟨X, hX, _⟩
  exact c1_no_realization ⟨X, hX⟩

theorem c1_vacuous_universal : ∀ X : Config 6 3, Realizes X octaTiles → Separable X octaColour := by
  intro X hX
  exact (c1_no_realization ⟨X, hX⟩).elim

theorem c1_failed_iff : ¬ ((∀ X : Config 6 3, Realizes X octaTiles → Separable X octaColour) ↔
    SpineColouring octaTiles octaColour) := by
  intro h
  exact c1_not_spineColouring (h.mp c1_vacuous_universal)

def disjointTiles : Finset (Finset (Fin 7)) := {{0,1,2,3},{3,4,5,6}}

theorem c2_no_spine : ¬ ∃ a b : Fin 7, IsSpine disjointTiles a b := by
  unfold IsSpine disjointTiles
  decide +kernel

theorem c2_no_realization : ¬ ∃ X : Config 7 3, Realizes X disjointTiles := by
  rintro ⟨X, hX⟩
  have hc := tetStack_card (tetStack_of_stacking X hX.1 hX.2)
  have htwo : disjointTiles.card = 2 := by decide +kernel
  omega

theorem c2_no_blocking_realization :
    ¬ ∃ X : Config 7 3, Realizes X disjointTiles ∧ ∀ c : Fin 7 → Bool, Balanced disjointTiles c → ¬ Separable X c := by
  rintro ⟨X, hX, _⟩
  exact c2_no_realization ⟨X, hX⟩

theorem c2_failed_iff : ¬ ((∃ X : Config 7 3, Realizes X disjointTiles ∧
    ∀ c : Fin 7 → Bool, Balanced disjointTiles c → ¬ Separable X c) ↔
      ¬ ∃ a b : Fin 7, IsSpine disjointTiles a b) := by
  intro h
  exact c2_no_blocking_realization (h.mpr c2_no_spine)

end Laminar.Layer6b2Controls
