/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackDefs
import Laminar.FillFixtures
import Laminar.Fixtures
noncomputable section
open scoped Matrix
namespace Laminar
variable {n k : ℕ}

theorem stacking_card (X : Config n k) {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : Stacking X S K) :
    K.card + k = S.card := by
  sorry

theorem stacking_convex (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (h : Stacking X Finset.univ K) : ConvexPosition X := by
  sorry

theorem stacking_fill (X : Config n k) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (h : Stacking X Finset.univ K) :
    ∃ Sp : Finset (Finset (Fin n)), Tiling X Finset.univ ∅ K Sp ∧ Fills X Finset.univ K := by
  sorry

theorem fill_eq_stacking (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {K T Sp : Finset (Finset (Fin n))} (h : Stacking X Finset.univ K) (ht : Tiling X Finset.univ ∅ T Sp)
    (hf : Fills X Finset.univ T) : T = K := by
  sorry

theorem simplex_fill_iff_stacking (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) :
    (∃ T Sp : Finset (Finset (Fin n)), Tiling X Finset.univ ∅ T Sp ∧ Fills X Finset.univ T ∧
        ∀ t ∈ T, t.card = k + 1) ↔
      ∃ K : Finset (Finset (Fin n)), Stacking X Finset.univ K := by
  sorry

theorem stacking_separators (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (h : Stacking X Finset.univ K) (τ : Finset (Fin n)) :
    SeparatingIn X Finset.univ τ ↔
      τ.card = k ∧ ∃ s₁ ∈ K, ∃ s₂ ∈ K, s₁ ≠ s₂ ∧ τ ⊆ s₁ ∧ τ ⊆ s₂ := by
  sorry

theorem pieces_tree (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) : (pieceGraph X).IsTree := by
  sorry

theorem fill_any_first_split (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))} (hr : SepReached X C inh)
    (hfill : ∃ T Sp : Finset (Finset (Fin n)), Tiling X C inh T Sp ∧ Fills X C T)
    {σ : Finset (Fin n)} (hσ : SeparatingIn X C σ) :
    ∃ (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (T₁ T₂ Sp₁ Sp₂ : Finset (Finset (Fin n))),
      SplitWitness X C inh σ g ∧
      Tiling X (childPts X C σ g) (childInh X C inh σ g) T₁ Sp₁ ∧
      Tiling X (childPts X C σ (-g)) (childInh X C inh σ (-g)) T₂ Sp₂ ∧
      Fills X C (T₁ ∪ T₂) := by
  sorry

theorem positive_stacking {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X) :
    Stacking X Finset.univ (positiveTiles m) := by
  sorry

theorem positive_fill {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X) :
    (∃ Sp : Finset (Finset (Fin (m + 4))), Tiling X Finset.univ ∅ (positiveTiles m) Sp ∧
        Fills X Finset.univ (positiveTiles m)) ∧
      ∀ T Sp : Finset (Finset (Fin (m + 4))), Tiling X Finset.univ ∅ T Sp → Fills X Finset.univ T →
        T = positiveTiles m := by
  sorry

end Laminar
namespace Laminar.StackFixtures
open Laminar

theorem stack6_stacking :
    Stacking SeparatorFixtures.stack6 Finset.univ FillFixtures.stack6Tiles := by
  sorry

theorem moment6_positive : AllPositive Fixtures.moment6 := by
  sorry

end Laminar.StackFixtures
