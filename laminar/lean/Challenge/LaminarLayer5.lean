/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourDefs

/-! # Laminar, layer 5: the frozen statements (to be frozen in `Challenge/LaminarLayer5.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-! ## The geometric stackings of layer 3 are abstract stacked fills -/

/-- In general position, a stacking of layer 3 in `ℝ³` is an abstract stacked fill: each stacked label is placed
beyond a hull facet, and the hull facets are the faces lying in exactly one tile. -/
theorem tetStack_of_stacking (X : Config n 3) (hgp : GeneralPosition X) {S : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} (h : Stacking X S K) : TetStack S K := by
  sorry

/-! ## Counts of a stacked fill (`sec:sections`) -/

/-- A stacked fill of `n` labels has `3n − 6` edges. -/
theorem tetStack_edge_ncard {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) :
    {e : Finset (Fin n) | e.card = 2 ∧ ∃ T ∈ K, e ⊆ T}.ncard = 3 * n - 6 := by
  sorry

/-- A stacked fill of `n` labels has `2n − 4` faces lying in exactly one tile (the hull facets, `2t + 2`). -/
theorem tetStack_boundary_ncard {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) :
    {F : Finset (Fin n) | F.card = 3 ∧ ∃! T, T ∈ K ∧ F ⊆ T}.ncard = 2 * n - 4 := by
  sorry

/-! ## Balanced colourings (`prop:disks`) -/

/-- **`prop:disks`(a).** A stacked fill has exactly six labelled balanced colourings, three up to exchanging the
colours. -/
theorem balanced_ncard {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) :
    {c : Fin n → Bool | Balanced K c}.ncard = 6 := by
  sorry

/-- Exchanging the two colours keeps a colouring balanced. -/
theorem balanced_not {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : TetStack S K) {c : Fin n → Bool}
    (hc : Balanced K c) : Balanced K fun a => !c a := by
  sorry

/-- **`prop:disks`(c).** The monochromatic edges of a balanced colouring form two trees, one spanning each colour class. -/
theorem mono_isTree {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) {c : Fin n → Bool}
    (hc : Balanced K c) (col : Bool) : ((monoGraph K c).induce {a | c a = col}).IsTree := by
  sorry

/-- **`prop:disks`(d).** A colour class has exactly two labels iff they span a spine. -/
theorem class_two_iff_spine {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) {c : Fin n → Bool}
    (hc : Balanced K c) (col : Bool) :
    {a | c a = col}.ncard = 2 ↔ ∃ a b, IsSpine K a b ∧ {x | c x = col} = {a, b} := by
  sorry

/-- **`prop:disks`(d).** Each spine gives a balanced colouring: its two labels against the rest. -/
theorem spine_balanced {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : TetStack S K) {a b : Fin n}
    (hs : IsSpine K a b) : Balanced K fun x => decide (x = a ∨ x = b) := by
  sorry

/-- The count behind `prop:sections`: a balanced colouring has `2n − 4` edges of mixed colour (`3n − 6` edges, `n − 2`
of them in the two trees). -/
theorem mixed_edge_ncard {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) {c : Fin n → Bool}
    (hc : Balanced K c) :
    {e : Finset (Fin n) | e.card = 2 ∧ (∃ T ∈ K, e ⊆ T) ∧ ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b}.ncard = 2 * n - 4 := by
  sorry

/-- The count behind `prop:coexist`: every edge is monochromatic in exactly one of the three colourings, so in exactly
two labelled balanced colourings. -/
theorem edge_mono_ncard {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) {a b : Fin n} (hab : a ≠ b)
    (he : ∃ T ∈ K, a ∈ T ∧ b ∈ T) : {c : Fin n → Bool | Balanced K c ∧ c a = c b}.ncard = 2 := by
  sorry

/-! ## Thin colourings and the fills that allow them (`prop:twosections`) -/

/-- **`prop:twosections`, first step.** If some balanced colouring is thin, every tile shares a face with at most two
others: the dual tree is a path. -/
theorem thin_dual_path {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K)
    (hthin : ∃ c, Balanced K c ∧ Thin K c) : ∀ T ∈ K, tileDegree K T ≤ 2 := by
  sorry

/-- **`prop:twosections`, last sentence (abstract half).** For `n ≥ 6`, a fill with a thin colouring has two thin
colourings up to exchange (four labelled) if it is a book, that is, has a spine, and one (two labelled) otherwise. -/
theorem thin_ncard (hn : 6 ≤ n) {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K)
    (hthin : ∃ c, Balanced K c ∧ Thin K c) :
    ((∃ a b, IsSpine K a b) → {c : Fin n → Bool | Balanced K c ∧ Thin K c}.ncard = 4) ∧
      ((¬ ∃ a b, IsSpine K a b) → {c : Fin n → Bool | Balanced K c ∧ Thin K c}.ncard = 2) := by
  sorry

/-- **Burnside's step in `prop:twosections`.** The compositions of `L ≥ 1` up to reversal number
`(2^(L−1) + 2^⌊L/2⌋)/2`. -/
theorem compositions_reversal_ncard {L : ℕ} (hL : 1 ≤ L) :
    {O : Set (List ℕ) | ∃ l ∈ compositions L, O = {l, l.reverse}}.ncard = (2 ^ (L - 1) + 2 ^ (L / 2)) / 2 := by
  sorry

/-- **`prop:twosections`, the correspondence.** Up to relabelling, the fills of `n ≥ 6` labels with a thin colouring
are as many as the compositions of `n − 5` up to reversal. -/
theorem thin_fill_classes_eq (hn : 6 ≤ n) :
    (fillClasses n fun K => ∃ c, Balanced K c ∧ Thin K c).ncard =
      {O : Set (List ℕ) | ∃ l ∈ compositions (n - 5), O = {l, l.reverse}}.ncard := by
  sorry

/-- **`prop:twosections`, the count.** Up to relabelling there is one such fill for `n = 6` and
`2^(n−7) + 2^(⌊(n−5)/2⌋−1)` for `n ≥ 7`. -/
theorem thin_fill_classes_ncard (hn : 6 ≤ n) :
    (fillClasses n fun K => ∃ c, Balanced K c ∧ Thin K c).ncard =
      if n = 6 then 1 else 2 ^ (n - 7) + 2 ^ ((n - 5) / 2 - 1) := by
  sorry

end Laminar
