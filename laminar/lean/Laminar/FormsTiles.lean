/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsFlip
noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {n k : ℕ}

lemma forms_tile_ordered (X : Config n k) (t : Finset (Fin n)) (s : Fin (k + 1) → Fin n)
    (ht : t.card = k + 1) (hs : ∀ i, s i ∈ t) (hm : StrictMono s) (x : Fin k → ℝ) :
    tileForm X t x = simplexForm (X ∘ s) x := by
  rw [tileForm, dif_pos ht, ← Finset.orderEmbOfFin_unique ht hs hm]

lemma forms_tile_erase (X : Config (k + 2) k) (j : Fin (k + 2)) (x : Fin k → ℝ) :
    tileForm X (Finset.univ.erase j) x = simplexForm (X ∘ j.succAbove) x := by
  apply forms_tile_ordered
  · simp
  · intro i; simp [Fin.succAbove_ne]
  · exact Fin.strictMono_succAbove j
end Laminar
