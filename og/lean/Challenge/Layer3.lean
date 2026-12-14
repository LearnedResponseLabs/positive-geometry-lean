/- SPDX-License-Identifier: Apache-2.0
   Frozen layer_3 statements: the exponent support of S_N and the chart splitting, `sec:support-splitting` of
   the OG manuscript. Every statement quantifies over every rank N >= 2 (every N where no bound is written) and,
   for the splitting, every odd prime p. Only this Challenge file may contain proof placeholders. -/
import OG.Layer3Defs

open Matrix BigOperators MvPolynomial
namespace OG.Layer3

/-! Unfoldings: layer 0's objects, unchanged. -/
example (N : ℕ) (j : Fin N) : (pairsIn N j).card = pairCount N j := rfl
example (N : ℕ) : S N = ∏ j : Fin N, facet (genericSkew N) j := rfl
example (N : ℕ) (j : Fin N) : facet (genericSkew N) j = plucker (lift (genericSkew N)) (cycInterval N j.val N) := rfl

/-! `lem:cut-pairs`. Its count `∑ p_j = N choose 2` is layer 0's `pair_count_sum`. -/

/-- (i) `n = 2 p_j + |T_j|` and `|Z_j| = p_j`. -/
theorem cut_pairs_count (N : ℕ) (j : Fin N) :
    N = 2 * (pairsIn N j).card + (cutPairs N j).card ∧ (absent N j).card = (pairsIn N j).card := by
  sorry

/-- (ii), zero-based: the lower cut pair `k` has `2k+1 = j`; the upper cut pair has `2k = j + N - 1`. -/
theorem cut_pairs_location (N : ℕ) (j k : Fin N) :
    (k ∈ lowerCut N j ↔ 2 * k.val + 1 = j.val) ∧ (k ∈ upperCut N j ↔ 2 * k.val = j.val + N - 1) := by
  sorry

/-- (iii) Every pair is cut by exactly one facet. -/
theorem cut_pairs_once (N : ℕ) (k : Fin N) :
    (Finset.univ.filter fun j : Fin N => k ∈ cutPairs N j).card = 1 := by
  sorry

/-! `lem:sum-class`. -/

/-- The sum classes partition the edges of `K_N`. -/
theorem sum_class_partition (N : ℕ) (e : SkewVar N) :
    (Finset.univ.filter fun j : Fin N => e ∈ sumClass N j).card = 1 := by
  sorry

/-- `|M_j| = p_j`. -/
theorem sum_class_card (N : ℕ) (j : Fin N) : (sumClass N j).card = (pairsIn N j).card := by
  sorry

/-- `M_j` is a perfect matching between `P_j` and `Z_j`. (Which matching, the reversal, is fixed by
    `newton_lowest`'s weight clause.) -/
theorem sum_class_matching (N : ℕ) (j : Fin N) :
    (∀ e ∈ sumClass N j, (e.val.1 ∈ pairsIn N j ∧ e.val.2 ∈ absent N j) ∨
        (e.val.2 ∈ pairsIn N j ∧ e.val.1 ∈ absent N j)) ∧
    ∀ x ∈ pairsIn N j ∪ absent N j,
      ((sumClass N j).filter fun e => e.val.1 = x ∨ e.val.2 = x).card = 1 := by
  sorry

/-! `lem:minor-degrees`. -/

theorem minor_degrees (N : ℕ) (rows cols : Finset (Fin N)) (h : rows.card = cols.card) :
    (∀ b ∈ (minorRC (genericSkew N) rows cols).support, ∀ x : Fin N,
      vdeg b x = (if x ∈ rows then 1 else 0) + (if x ∈ cols then 1 else 0)) ∧
    (Disjoint rows cols →
      (minorRC (genericSkew N) rows cols).support.card = rows.card.factorial ∧
      ∀ b ∈ (minorRC (genericSkew N) rows cols).support,
        (minorRC (genericSkew N) rows cols).coeff b = 1 ∨
        (minorRC (genericSkew N) rows cols).coeff b = -1) := by
  sorry

/-! `prop:minor-expansion`. -/

theorem minor_expansion (N : ℕ) (hN : 2 ≤ N) (j : Fin N) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ η : Finset (Fin N) → ℤ, (∀ Y, η Y = 1 ∨ η Y = -1) ∧
      facet (genericSkew N) j = C ε * 2 ^ (pairsIn N j).card *
        ∑ Y ∈ (cutPairs N j).powerset,
          C (η Y) * minorRC (genericSkew N) (absent N j ∪ Y) (pairsIn N j ∪ Y) := by
  sorry

/-! `lem:degree-profile` and `thm:degree-dichotomy`. -/

theorem degree_profile (N : ℕ) (hN : 2 ≤ N) (j : Fin N) (b : SkewVar N →₀ ℕ)
    (hb : b ∈ (facet (genericSkew N) j).support) (x : Fin N) :
    (x ∉ cutPairs N j → vdeg b x = 1) ∧ (x ∈ cutPairs N j → vdeg b x = 0 ∨ vdeg b x = 2) := by
  sorry

theorem degree_dichotomy (N : ℕ) (hN : 2 ≤ N) (b : SkewVar N →₀ ℕ) (hb : b ∈ (S N).support)
    (x : Fin N) : vdeg b x = N - 1 ∨ vdeg b x = N + 1 := by
  sorry

/-! `thm:trace-vacuity`. -/

theorem trace_vacuity (N p : ℕ) (hN : 2 ≤ N) (hp : 3 ≤ p) (hodd : p % 2 = 1)
    (bs : Fin (p - 1) → (SkewVar N →₀ ℕ)) (hbs : ∀ t, bs t ∈ (S N).support)
    (hcong : ∀ e, (∑ t, bs t) e % p = p - 1) :
    ∑ t, bs t = (p - 1) • ones N := by
  sorry

/-! `thm:newton-vertex`. -/

/-- (i) The lowest part of `F_j` is `±2^{p_j} det A[Z_j, P_j]`, of degree `p_j`, with `p_j!` monomials, and the
    weight attains its maximum on it at exactly one monomial, `M_j`. -/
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
  sorry

/-- (ii) The only way to write `∏_{i<k} a_ik` as a product of monomials of `F_1, ..., F_N`. -/
theorem newton_unique_factorization (N : ℕ) (hN : 2 ≤ N) (bs : Fin N → (SkewVar N →₀ ℕ))
    (hbs : ∀ j, bs j ∈ (facet (genericSkew N) j).support) (hsum : ∑ j, bs j = ones N) :
    ∀ j, bs j = edgeIndicator (sumClass N j) := by
  sorry

/-- (ii) Its coefficient in `S_N` is `±2^N` (the paper's `N` is `n choose 2`). -/
theorem newton_coefficient (N : ℕ) (hN : 2 ≤ N) :
    (S N).coeff (ones N) = 2 ^ N.choose 2 ∨ (S N).coeff (ones N) = -2 ^ N.choose 2 := by
  sorry

/-- (iii) `∏_{i<k} a_ik` is a vertex of the Newton polytope of `S_N`. -/
theorem newton_vertex (N : ℕ) (hN : 2 ≤ N) :
    (fun e => ((ones N e : ℕ) : ℚ)) ∈ Set.extremePoints ℚ
      (convexHull ℚ ((fun b : SkewVar N →₀ ℕ => fun e => ((b e : ℕ) : ℚ)) ''
        ((S N).support : Set (SkewVar N →₀ ℕ)))) := by
  sorry

/-- (iii) For every `e ≥ 1` the coefficient of `(∏ a_ik)^e` in `S_N^e` is `(±2^N)^e`, and `2^{Ne}` for even `e`. -/
theorem newton_power_coefficient (N : ℕ) (hN : 2 ≤ N) (e : ℕ) (he : 1 ≤ e) :
    ((S N) ^ e).coeff (e • ones N) = ((S N).coeff (ones N)) ^ e ∧
    (Even e → ((S N) ^ e).coeff (e • ones N) = 2 ^ (N.choose 2 * e)) := by
  sorry

/-! The trace, and `thm:chart-splitting-unconditional`. -/

theorem frobTrace_add (p : ℕ) {σ : Type*} [Fintype σ] [DecidableEq σ] (f g : MvPolynomial σ (ZMod p)) :
    frobTrace p (f + g) = frobTrace p f + frobTrace p g := by
  sorry

/-- `Tr(F_*(f^p g)) = f Tr(F_* g)`: the trace is `F_*R`-linear, the property that makes `φ` below a map of
    `R`-modules `F_*R → R`. -/
theorem frobTrace_frobenius (p : ℕ) [Fact p.Prime] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f g : MvPolynomial σ (ZMod p)) :
    frobTrace p (f ^ p * g) = f * frobTrace p g := by
  sorry

/-- `Tr(F_* S_N^{p-1}) = 1` in `F_p[a_ik]`, for every `N ≥ 2` and every odd prime `p`. -/
theorem chart_splitting (N p : ℕ) [Fact p.Prime] (hN : 2 ≤ N) (hp : p ≠ 2) :
    frobTrace p (sModP N p ^ (p - 1)) = 1 := by
  sorry

/-- So `φ = Tr(F_*(S_N^{p-1} ·))` is a Frobenius splitting of `F_p[a_ik]`: additive, `φ(f^p g) = f φ(g)`,
    and `φ(1) = 1`. -/
theorem splitting_map (N p : ℕ) [Fact p.Prime] (hN : 2 ≤ N) (hp : p ≠ 2) :
    splittingMap N p 1 = 1 ∧
    (∀ f g, splittingMap N p (f + g) = splittingMap N p f + splittingMap N p g) ∧
    ∀ f g, splittingMap N p (f ^ p * g) = f * splittingMap N p g := by
  sorry

/-- Each facet ideal is compatibly split: `φ((F_j)) ⊆ (F_j)` (`lem:compatible-splitting`(iv), last clause). -/
theorem facets_compatible (N p : ℕ) [Fact p.Prime] (j : Fin N) (g : MvPolynomial (SkewVar N) (ZMod p)) :
    facetModP N p j ∣ splittingMap N p (facetModP N p j * g) := by
  sorry

end OG.Layer3
