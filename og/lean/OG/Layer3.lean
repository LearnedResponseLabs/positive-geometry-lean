/- SPDX-License-Identifier: Apache-2.0
   Partial layer-3 proof candidate, 2026-11-02. Open statements are enumerated in the completion manifest. -/
import OG.Layer3.Combinatorics
import OG.Layer3.MinorDistinct
import OG.Layer3.FacetDegrees
import OG.Layer3.DegreeDichotomy
import OG.Layer3.TraceVacuity
import OG.Layer3.Trace
import OG.Layer3.Compatibility
import OG.Layer3.Controls

/- Keep the frozen ZMod.commRing instance path in theorem types after finite-field helper imports. -/
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

theorem cut_pairs_count (N : ℕ) (j : Fin N) :
    N = 2 * (pairsIn N j).card + (cutPairs N j).card ∧ (absent N j).card = (pairsIn N j).card := by
  exact core_cut_pairs_count N j

theorem cut_pairs_location (N : ℕ) (j k : Fin N) :
    (k ∈ lowerCut N j ↔ 2 * k.val + 1 = j.val) ∧ (k ∈ upperCut N j ↔ 2 * k.val = j.val + N - 1) := by
  exact core_cut_pairs_location N j k

theorem cut_pairs_once (N : ℕ) (k : Fin N) :
    (Finset.univ.filter fun j : Fin N => k ∈ cutPairs N j).card = 1 := by
  exact core_cut_pairs_once N k

theorem sum_class_partition (N : ℕ) (e : SkewVar N) :
    (Finset.univ.filter fun j : Fin N => e ∈ sumClass N j).card = 1 := by
  exact core_sum_class_partition N e

theorem sum_class_card (N : ℕ) (j : Fin N) : (sumClass N j).card = (pairsIn N j).card := by
  exact core_sum_class_card N j

theorem sum_class_matching (N : ℕ) (j : Fin N) :
    (∀ e ∈ sumClass N j, (e.val.1 ∈ pairsIn N j ∧ e.val.2 ∈ absent N j) ∨
        (e.val.2 ∈ pairsIn N j ∧ e.val.1 ∈ absent N j)) ∧
    ∀ x ∈ pairsIn N j ∪ absent N j,
      ((sumClass N j).filter fun e => e.val.1 = x ∨ e.val.2 = x).card = 1 := by
  exact core_sum_class_matching N j

theorem minor_degrees (N : ℕ) (rows cols : Finset (Fin N)) (h : rows.card = cols.card) :
    (∀ b ∈ (minorRC (genericSkew N) rows cols).support, ∀ x : Fin N,
      vdeg b x = (if x ∈ rows then 1 else 0) + (if x ∈ cols then 1 else 0)) ∧
    (Disjoint rows cols →
      (minorRC (genericSkew N) rows cols).support.card = rows.card.factorial ∧
      ∀ b ∈ (minorRC (genericSkew N) rows cols).support,
        (minorRC (genericSkew N) rows cols).coeff b = 1 ∨
        (minorRC (genericSkew N) rows cols).coeff b = -1) := by
  exact core_minor_degrees N rows cols h

theorem degree_profile (N : ℕ) (hN : 2 ≤ N) (j : Fin N) (b : SkewVar N →₀ ℕ)
    (hb : b ∈ (facet (genericSkew N) j).support) (x : Fin N) :
    (x ∉ cutPairs N j → vdeg b x = 1) ∧ (x ∈ cutPairs N j → vdeg b x = 0 ∨ vdeg b x = 2) := by
  exact core_degree_profile N hN j b hb x

theorem degree_dichotomy (N : ℕ) (hN : 2 ≤ N) (b : SkewVar N →₀ ℕ) (hb : b ∈ (S N).support)
    (x : Fin N) : vdeg b x = N - 1 ∨ vdeg b x = N + 1 := by
  exact core_degree_dichotomy N hN b hb x

theorem trace_vacuity (N p : ℕ) (hN : 2 ≤ N) (hp : 3 ≤ p) (hodd : p % 2 = 1)
    (bs : Fin (p - 1) → (SkewVar N →₀ ℕ)) (hbs : ∀ t, bs t ∈ (S N).support)
    (hcong : ∀ e, (∑ t, bs t) e % p = p - 1) :
    ∑ t, bs t = (p - 1) • ones N := by
  exact core_trace_vacuity N p hN hp hodd bs hbs hcong

theorem frobTrace_add (p : ℕ) {σ : Type*} [Fintype σ] [DecidableEq σ] (f g : MvPolynomial σ (ZMod p)) :
    frobTrace p (f + g) = frobTrace p f + frobTrace p g := by
  exact core_frobTrace_add p f g

attribute [-instance] ZMod.instField in
theorem frobTrace_frobenius (p : ℕ) [Fact p.Prime] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f g : MvPolynomial σ (ZMod p)) :
    frobTrace p (f ^ p * g) = f * frobTrace p g := by
  exact core_frobTrace_frobenius p f g

attribute [-instance] ZMod.instField in
theorem facets_compatible (N p : ℕ) [Fact p.Prime] (j : Fin N) (g : MvPolynomial (SkewVar N) (ZMod p)) :
    facetModP N p j ∣ splittingMap N p (facetModP N p j * g) := by
  exact core_facets_compatible N p j g

end OG.Layer3
