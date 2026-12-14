/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackDefs

/-! # Laminar, layer 5: definitions (to be frozen in `Laminar/ColourDefs.lean`)

The combinatorics of balanced colourings of a stacked fill in `ℝ³` (the paper's `sec:sections`: `prop:disks`(a), (c),
(d), the counting behind `prop:sections` and `prop:coexist`, and `prop:twosections`), stated for abstract stacked fills
by tetrahedra. `tetStack_of_stacking` ties them to the geometric stackings of layer 3. The disk of `prop:disks`(b), the
planar sections and every statement about realizations are left for layer 6. Labels are zero-based. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- An abstract stacked fill by tetrahedra: one tile of four labels; then a new label `p` is stacked on a face `F` (three
labels) lying in exactly one tile, adding the tile `F ∪ {p}`. In general position the stacking triangulations of
layer 3 in `ℝ³` are of this form (`tetStack_of_stacking`). -/
inductive TetStack : Finset (Fin n) → Finset (Finset (Fin n)) → Prop
  | tile {T : Finset (Fin n)} : T.card = 4 → TetStack T {T}
  | stack {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n} :
      TetStack S K → p ∉ S → F.card = 3 → (∃! T, T ∈ K ∧ F ⊆ T) → TetStack (insert p S) (insert (insert p F) K)

/-- A 2-colouring is balanced when every tile has exactly two labels of colour `true` (hence two of each colour). -/
def Balanced (K : Finset (Finset (Fin n))) (c : Fin n → Bool) : Prop :=
  ∀ T ∈ K, (T.filter fun a => c a = true).card = 2

/-- A spine: two distinct labels lying together in every tile. -/
def IsSpine (K : Finset (Finset (Fin n))) (a b : Fin n) : Prop :=
  a ≠ b ∧ ∀ T ∈ K, a ∈ T ∧ b ∈ T

/-- The monochromatic edges of a colouring: two labels of one colour lying together in some tile. -/
def monoGraph (K : Finset (Finset (Fin n))) (c : Fin n → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => c a = c b ∧ ∃ T ∈ K, a ∈ T ∧ b ∈ T

/-- A colouring is thin when each of its monochromatic edges lies in at most two tiles. -/
def Thin (K : Finset (Finset (Fin n))) (c : Fin n → Bool) : Prop :=
  ∀ a b : Fin n, a ≠ b → c a = c b → (K.filter fun T => a ∈ T ∧ b ∈ T).card ≤ 2

/-- The degree of a tile in the dual tree: the number of other tiles sharing a face with it. -/
def tileDegree (K : Finset (Finset (Fin n))) (T : Finset (Fin n)) : ℕ :=
  (K.filter fun T' => T' ≠ T ∧ (T ∩ T').card = 3).card

/-- Relabelling a set of tiles by a permutation of the labels. -/
def relabelTiles (σ : Equiv.Perm (Fin n)) (K : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  K.image (Finset.map σ.toEmbedding)

/-- The relabelling classes of the abstract stacked fills of all `n` labels having the property `P`. -/
def fillClasses (n : ℕ) (P : Finset (Finset (Fin n)) → Prop) : Set (Set (Finset (Finset (Fin n)))) :=
  {O | ∃ K, TetStack Finset.univ K ∧ P K ∧ O = Set.range fun σ : Equiv.Perm (Fin n) => relabelTiles σ K}

/-- The compositions of `L`: lists of positive integers with sum `L`. -/
def compositions (L : ℕ) : Set (List ℕ) :=
  {l | (∀ x ∈ l, 0 < x) ∧ l.sum = L}

end Laminar

