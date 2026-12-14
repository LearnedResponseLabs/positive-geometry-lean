/- SPDX-License-Identifier: Apache-2.0
   Frozen layer_4 statements (parent, 2026-11-02), each tested by the parent's exact Python mirror before this
   freeze (parent_controls/checks_layer4.py). Only this file may contain proof placeholders. Statement names follow
   the manuscript's labels; the controls at the end are false statements, stated as their negations. -/
import OG.Layer4Defs

open BigOperators

namespace OG.L4

/-- lem:zgen-exchange: an exchange at a gap whose endpoints are not partners changes the crossing number by one,
    up when the two chords at the gap do not cross and down when they do. -/
theorem exchange_xing {N : ℕ} (t : Matching N) (g : Fin (2 * N)) (h : t.partner g ≠ succ g) :
    (¬ crosses g (t.partner g) (succ g) (t.partner (succ g)) → xing (exchange t g) = xing t + 1) ∧
    (crosses g (t.partner g) (succ g) (t.partner (succ g)) → xing (exchange t g) + 1 = xing t) := by
  sorry

/-- thm:zgen-staircase, its statement about matchings: B_n has C(n,2) moves and each is legal; after C(k,2) moves
    the matching is sigma_k; B_n ends at the top matching; and the crossing number after m moves is m. -/
theorem staircase_build (N : ℕ) (hN : 2 ≤ N) :
    (staircase N).length = N.choose 2 ∧
    (∀ (m : ℕ) (hm : m < (staircase N).length),
      Legal (run (emptyMatching N) ((staircase N).take m)) (staircase N)[m]) ∧
    (∀ k ≤ N, (run (emptyMatching N) ((staircase N).take (k.choose 2))).encode = sigmaList N k) ∧
    run (emptyMatching N) (staircase N) = top N ∧
    (∀ m ≤ (staircase N).length, xing (run (emptyMatching N) ((staircase N).take m)) = m) := by
  sorry

/-- lem:zgen-consecutive, first sentence: in the presentation built by any gap list, an edge whose two endpoints
    are boundary vertices of the result joins cyclically consecutive labels. -/
theorem build_consecutive {N : ℕ} (gs : List (Fin (2 * N))) (e : Fin (buildGraph N gs).edgeCount)
    (a b : Fin N) (ha : ((buildGraph N gs).ends e).1 = (buildGraph N gs).boundary a)
    (hb : ((buildGraph N gs).ends e).2 = (buildGraph N gs).boundary b) :
    b.val = (a.val + 1) % N ∨ a.val = (b.val + 1) % N := by
  sorry

/-- lem:trajectory-lands, its combinatorial part: along any gap list that ends at the top matching, the
    trajectory set W^(m) of every facet interval is a transversal of the matching after m moves; in particular
    W^(0) is a transversal of the empty matching. -/
theorem trajectory_transversal {N : ℕ} (gs : List (Fin (2 * N))) (htop : run (emptyMatching N) gs = top N)
    (j : Fin (2 * N)) (m : ℕ) (hm : m ≤ gs.length) :
    IsTransversal (run (emptyMatching N) (gs.take m)) (trajAt gs (facetSet N j) m) := by
  sorry

/-- The count in the proof of thm:facet-half-under-V: for any gap list and any set, |E_j| - v = c_j. -/
theorem record_count {N : ℕ} (gs : List (Fin (2 * N))) (J : Finset (Fin (2 * N))) :
    ((record gs J).card : ℤ) - spikeCount gs = cValue gs J := by
  sorry

/-- prop:V-staircase, as the statement about matching positroids that its proof establishes (the cyclic-rank
    criterion of Lemma cyclic-rank is lean_og's IsBasis): along B_n, at every move at which the trajectory set of
    a facet interval I_j, j in [2n], splits the gap, that set is not a basis of the matching before the move. -/
theorem V_staircase (N : ℕ) (hN : 3 ≤ N) (j : Fin (2 * N)) (m : ℕ) (hm : m < (staircase N).length)
    (hsplit : Splits (trajAt (staircase N) (facetSet N j) (m + 1)) (staircase N)[m]) :
    ¬ IsBasis (run (emptyMatching N) ((staircase N).take m))
      (trajAt (staircase N) (facetSet N j) (m + 1)) := by
  sorry

/-- prop:cj-staircase: along B_n, c_j = p_j for every facet j in [n], with the closed form of its proof. -/
theorem cj_staircase (N : ℕ) (hN : 3 ≤ N) (j : Fin N) :
    cValue (staircase N) (cycInterval N j.val N) = (pairCount N j : ℤ) ∧
    pairCount N j = j.val / 2 + (N - j.val) / 2 := by
  sorry

/-- prop:scalar-cN's count along B_n: v = sum of mu_p is the number of spike moves, and the sum of the r_e over the
    edges, that is the sum of |E_j| over j in [n], is C(n,2) + n v. -/
theorem record_sum (N : ℕ) (hN : 3 ≤ N) :
    spikeCount (staircase N) = vCount N ∧
    ∑ j : Fin N, (record (staircase N) (cycInterval N j.val N)).card = N.choose 2 + N * vCount N := by
  sorry

/-- eq:positions: e(j, c) is the move at position posE j c, at the paper's gap 2j, for 0 <= c <= M_j; s(p, c) is
    the move at position posS p c, at the paper's gap 2p-1, for 0 <= c <= mu_p - 1; and these name every move. -/
theorem staircase_positions (N : ℕ) (hN : 3 ≤ N) :
    (∀ j c, 1 ≤ j → j + 1 ≤ N → c ≤ min (N - 1 - j) (j - 1) →
      ∃ h : posE j c - 1 < (staircase N).length, ((staircase N)[posE j c - 1]).val = 2 * j - 1) ∧
    (∀ p c, 1 ≤ p → p ≤ N → c < mu N p →
      ∃ h : posS p c - 1 < (staircase N).length, ((staircase N)[posS p c - 1]).val = 2 * p - 2) ∧
    (∀ q, 1 ≤ q → q ≤ N.choose 2 →
      (∃ j c, 1 ≤ j ∧ j + 1 ≤ N ∧ c ≤ min (N - 1 - j) (j - 1) ∧ posE j c = q) ∨
      (∃ p c, 1 ≤ p ∧ p ≤ N ∧ c < mu N p ∧ posS p c = q)) := by
  sorry

/-- lem:Z-monomials, for N >= 2: along any gap list, Z_S of the built presentation is the sum over sets of edge
    moves with label boundary S, each monomial carrying the spike parameters its running set forces. -/
theorem Z_monomials {N : ℕ} (hN : 2 ≤ N) (gs : List (Fin (2 * N))) (S : Finset (Fin N)) :
    Z (buildGraph N gs) (S.image (buildGraph N gs).boundary) = zFormula N gs S := by
  sorry

/-- lem:leading-monomial, with lem:min-degree inside it: for the weight eq:weight, Z_{kl} at G^st_n has a unique
    monomial of minimal weight, and its exponent vector is the indicator of rowSupport N k l. -/
theorem leading_monomial (N : ℕ) (hN : 3 ≤ N) (k l : ℕ) (hk : 1 ≤ k) (hkl : k < l) (hl : l ≤ N) :
    let G := buildGraph N (staircase N)
    let f := Z G {G.boundary ⟨k - 1, by omega⟩, G.boundary ⟨l - 1, by omega⟩}
    ∃ m ∈ f.support, (∀ e, m e = if e.val + 1 ∈ rowSupport N k l then 1 else 0) ∧
      ∀ m' ∈ f.support, m' ≠ m → weight N m < weight N m' := by
  sorry

/-- prop:leading-matrix: |det L| = 2^v. -/
theorem leading_matrix_det (N : ℕ) (hN : 3 ≤ N) : |(leadingMatrix N).det| = 2 ^ vCount N := by
  sorry

/-- What thm:jacobian-half's bridge case needs at G^st_n, proved here for that presentation without dominance:
    every bridge of G^st_n is a pendant edge at a boundary vertex of degree one (lem:bridge-pendant at G^st_n). -/
theorem staircase_bridges_pendant (N : ℕ) (hN : 3 ≤ N)
    (e : Fin (buildGraph N (staircase N)).edgeCount) (he : IsBridge (buildGraph N (staircase N)) e) :
    ∃ k : Fin N, (((buildGraph N (staircase N)).ends e).1 = (buildGraph N (staircase N)).boundary k ∨
        ((buildGraph N (staircase N)).ends e).2 = (buildGraph N (staircase N)).boundary k) ∧
      degree (buildGraph N (staircase N)) ((buildGraph N (staircase N)).boundary k) = 1 := by
  sorry

/-- lem:pendant-column's last sentence at G^st_n, from the trajectory record alone: an edge at a boundary vertex of
    degree one lies in exactly n - 1 of the frozen sets E_1, ..., E_n, so r_e = n - 1 and s_e = 1. -/
theorem staircase_pendant_record (N : ℕ) (hN : 3 ≤ N)
    (e : Fin (buildGraph N (staircase N)).edgeCount) (k : Fin N)
    (hk : ((buildGraph N (staircase N)).ends e).1 = (buildGraph N (staircase N)).boundary k ∨
      ((buildGraph N (staircase N)).ends e).2 = (buildGraph N (staircase N)).boundary k)
    (hdeg : degree (buildGraph N (staircase N)) ((buildGraph N (staircase N)).boundary k) = 1) :
    (Finset.univ.filter fun j : Fin N =>
      e.val ∈ record (staircase N) (cycInterval N j.val N)).card = N - 1 := by
  sorry

/-! Controls: each is the negation of a mutated statement, false as mutated. -/

/-- The partner hypothesis of exchange_xing cannot be dropped: at N = 1 the gap 0 sits on a chord. -/
theorem exchange_partner_control :
    ¬ ∀ (t : Matching 1) (g : Fin 2), ¬ crosses g (t.partner g) (succ g) (t.partner (succ g)) →
      xing (exchange t g) = xing t + 1 := by
  sorry

/-- B_3 with its second and third moves exchanged, (1, 2, 3), is illegal at its second move. -/
theorem staircase_swap_control :
    ¬ Legal (run (emptyMatching 3) (toGaps 3 [1])) (⟨2, by omega⟩ : Fin 6) := by
  sorry

/-- (V) read at the matching after the move fails along B_3. -/
theorem V_after_control : ∃ (j : Fin 6) (m : ℕ) (hm : m < (staircase 3).length),
    Splits (trajAt (staircase 3) (facetSet 3 j) (m + 1)) (staircase 3)[m] ∧
    IsBasis (run (emptyMatching 3) ((staircase 3).take (m + 1))) (trajAt (staircase 3) (facetSet 3 j) (m + 1)) := by
  sorry

/-- (V) is false for an arbitrary transversal that splits the gap (rem:V-scope): at N = 3, at the top matching. -/
theorem V_arbitrary_control : ∃ (g : Fin (2 * 3)) (W : Finset (Fin (2 * 3))),
    Legal (exchange (top 3) g) g ∧ IsTransversal (top 3) W ∧ Splits W g ∧ IsBasis (exchange (top 3) g) W := by
  sorry

/-- c_j = p_j with the facet index shifted by one fails at N = 4. -/
theorem cj_shift_control : cValue (staircase 4) (cycInterval 4 0 4) ≠ (pairCount 4 ⟨1, by omega⟩ : ℤ) := by
  sorry

/-- The leading matrix with every edge of a row taken at level 0 is singular at N = 4. -/
theorem leading_level0_control : (leadingMatrixLevel0 4).det = 0 := by
  sorry

/-- After the first four moves of B_4 a bridge is not a pendant edge at a boundary vertex of degree one, so
    staircase_bridges_pendant is a statement about the finished build. -/
theorem prefix_bridge_control :
    ∃ e : Fin (buildGraph 4 ((staircase 4).take 4)).edgeCount,
      IsBridge (buildGraph 4 ((staircase 4).take 4)) e ∧
      ¬ ∃ k : Fin 4, (((buildGraph 4 ((staircase 4).take 4)).ends e).1 =
            (buildGraph 4 ((staircase 4).take 4)).boundary k ∨
          ((buildGraph 4 ((staircase 4).take 4)).ends e).2 = (buildGraph 4 ((staircase 4).take 4)).boundary k) ∧
        degree (buildGraph 4 ((staircase 4).take 4)) ((buildGraph 4 ((staircase 4).take 4)).boundary k) = 1 := by
  sorry

/-- lem:zgen-consecutive read in the linear order fails: at N = 3 the edge at gap 5 joins the labels 2 and 0. -/
theorem consecutive_linear_control :
    ∃ (e : Fin (buildGraph 3 (toGaps 3 [5])).edgeCount) (a b : Fin 3),
      ((buildGraph 3 (toGaps 3 [5])).ends e).1 = (buildGraph 3 (toGaps 3 [5])).boundary a ∧
      ((buildGraph 3 (toGaps 3 [5])).ends e).2 = (buildGraph 3 (toGaps 3 [5])).boundary b ∧
      b.val ≠ a.val + 1 ∧ a.val ≠ b.val + 1 := by
  sorry

/-- trajectory_transversal needs the gap list to end at the top: with no move at N = 2, I_0 = {0, 1} is a chord of
    the empty matching. -/
theorem transversal_top_control : ¬ IsTransversal (run (emptyMatching 2) []) (facetSet 2 0) := by
  sorry

/-- Z_monomials needs N >= 2: at N = 1 the edge move at gap 1 is a loop, which the label-pair count reads as
    odd at its label. -/
theorem Z_monomials_loop_control :
    Z (buildGraph 1 (toGaps 1 [1])) ((∅ : Finset (Fin 1)).image (buildGraph 1 (toGaps 1 [1])).boundary) ≠
      zFormula 1 (toGaps 1 [1]) ∅ := by
  sorry

end OG.L4
