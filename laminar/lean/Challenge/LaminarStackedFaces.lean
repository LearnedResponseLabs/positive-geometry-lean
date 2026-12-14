/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFacesDefs
noncomputable section
open scoped Matrix
namespace Laminar
variable {n k : ℕ}

theorem hullGraph_adj_iff (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X) (hn : k ≤ n) (a b : Fin n) :
    (hullGraph X).Adj a b ↔ a ≠ b ∧ ∃ F : Finset (Fin n), SupportingIn X Finset.univ F ∧ a ∈ F ∧ b ∈ F := by
  sorry

theorem stackedBoundary_convex (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X) (h : StackedBoundary X) :
    ConvexPosition X := by
  sorry

theorem stacking_facets (X : Config n k) (hgp : GeneralPosition X) {S : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} (h : Stacking X S K) (F : Finset (Fin n)) :
    SupportingIn X S F ↔ F.card = k ∧ ∃! s, s ∈ K ∧ F ⊆ s := by
  sorry

theorem stacking_graph (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (h : Stacking X Finset.univ K) (a b : Fin n) :
    (hullGraph X).Adj a b ↔ a ≠ b ∧ ∃ s ∈ K, a ∈ s ∧ b ∈ s := by
  sorry

theorem beyondOnly_of_degree (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X) {S N : Finset (Fin n)}
    {v : Fin n} (hv : v ∈ S) (hS : k + 2 ≤ S.card)
    (hc : ∀ a ∈ S, X a ∉ convexHull ℝ (X '' (↑(S.erase a) : Set (Fin n))))
    (hN : ∀ w, w ∈ N ↔ w ∈ S ∧ w ≠ v ∧ HullFaceIn X S {v, w}) (hcard : N.card = k) :
    BeyondOnly X (S.erase v) N v := by
  sorry

theorem stackedBoundary_of_stacking (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (h : Stacking X Finset.univ K) : StackedBoundary X := by
  sorry

theorem stacking_of_stackedBoundary (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    (h : StackedBoundary X) : ∃ K : Finset (Finset (Fin n)), Stacking X Finset.univ K := by
  sorry

theorem stacking_iff_stackedBoundary (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) :
    (∃ K : Finset (Finset (Fin n)), Stacking X Finset.univ K) ↔ ConvexPosition X ∧ StackedBoundary X := by
  sorry

theorem separatingIn_iff_faces (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X) (S τ : Finset (Fin n)) :
    SeparatingIn X S τ ↔
      τ ⊆ S ∧ τ.card = k ∧ ¬ HullFaceIn X S τ ∧ ∀ u ∈ τ, HullFaceIn X S (τ.erase u) := by
  sorry

end Laminar
