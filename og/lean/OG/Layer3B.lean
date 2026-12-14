/- SPDX-License-Identifier: Apache-2.0
   Layer 3B proof candidate. All eight additional frozen targets are declared below. -/
import OG.Layer3B.TraceReductions
import OG.Layer3B.MinorExpansion
import OG.Layer3B.Lowest
import OG.Layer3B.NewtonBookkeeping
import OG.Layer3B.Coefficient
import OG.Layer3B.PowerTrace
import OG.Layer3B.Vertex

open Matrix BigOperators MvPolynomial
namespace OG.Layer3

theorem minor_expansion (N : ℕ) (hN : 2 ≤ N) (j : Fin N) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ η : Finset (Fin N) → ℤ, (∀ Y, η Y = 1 ∨ η Y = -1) ∧
      facet (genericSkew N) j = C ε * 2 ^ (pairsIn N j).card *
        ∑ Y ∈ (cutPairs N j).powerset,
          C (η Y) * minorRC (genericSkew N) (absent N j ∪ Y) (pairsIn N j ∪ Y) := by
  exact core_minor_expansion_b N hN j

theorem newton_lowest (N : ℕ) (hN : 2 ≤ N) (j : Fin N) :
    (∀ b ∈ (facet (genericSkew N) j).support, (pairsIn N j).card ≤ totalDeg b) ∧
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      homogeneousComponent (pairsIn N j).card (facet (genericSkew N) j) =
        C ε * 2 ^ (pairsIn N j).card * minorRC (genericSkew N) (absent N j) (pairsIn N j)) ∧
    (homogeneousComponent (pairsIn N j).card (facet (genericSkew N) j)).support.card =
      (pairsIn N j).card.factorial ∧
    edgeIndicator (sumClass N j) ∈
      (homogeneousComponent (pairsIn N j).card (facet (genericSkew N) j)).support ∧
    ∀ b ∈ (homogeneousComponent (pairsIn N j).card (facet (genericSkew N) j)).support,
      b ≠ edgeIndicator (sumClass N j) → weight b < weight (edgeIndicator (sumClass N j)) := by
  exact core_newton_lowest_b N hN j

theorem newton_unique_factorization (N : ℕ) (hN : 2 ≤ N) (bs : Fin N → (SkewVar N →₀ ℕ))
    (hbs : ∀ j, bs j ∈ (facet (genericSkew N) j).support) (hsum : ∑ j, bs j = ones N) :
    ∀ j, bs j = edgeIndicator (sumClass N j) := by
  exact core_newton_unique_factorization_b N hN bs hbs hsum

theorem newton_coefficient (N : ℕ) (hN : 2 ≤ N) :
    (S N).coeff (ones N) = 2 ^ N.choose 2 ∨ (S N).coeff (ones N) = -2 ^ N.choose 2 := by
  exact core_newton_coefficient_b N hN

theorem newton_power_coefficient (N : ℕ) (hN : 2 ≤ N) (e : ℕ) (he : 1 ≤ e) :
    ((S N) ^ e).coeff (e • ones N) = ((S N).coeff (ones N)) ^ e ∧
    (Even e → ((S N) ^ e).coeff (e • ones N) = 2 ^ (N.choose 2 * e)) := by
  exact core_newton_power_coefficient_b N hN e he

theorem chart_splitting (N p : ℕ) [Fact p.Prime] (hN : 2 ≤ N) (hp : p ≠ 2) :
    frobTrace p (sModP N p ^ (p - 1)) = 1 := by
  exact core_chart_splitting_b N p hN hp

theorem splitting_map (N p : ℕ) [Fact p.Prime] (hN : 2 ≤ N) (hp : p ≠ 2) :
    splittingMap N p 1 = 1 ∧
    (∀ f g, splittingMap N p (f + g) = splittingMap N p f + splittingMap N p g) ∧
    ∀ f g, splittingMap N p (f ^ p * g) = f * splittingMap N p g := by
  exact core_splitting_map_b N p hN hp

theorem newton_vertex (N : ℕ) (hN : 2 ≤ N) :
    (fun e => ((ones N e : ℕ) : ℚ)) ∈ Set.extremePoints ℚ
      (convexHull ℚ ((fun b : SkewVar N →₀ ℕ => fun e => ((b e : ℕ) : ℚ)) ''
        ((S N).support : Set (SkewVar N →₀ ℕ)))) := by
  exact core_newton_vertex_b N hN

end OG.Layer3
