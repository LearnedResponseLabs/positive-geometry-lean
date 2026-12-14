/- SPDX-License-Identifier: Apache-2.0
   Layer 4 proof candidate: completed frozen statements in their frozen order. -/
import OG.Layer4.Counts
import OG.Layer4.Exchange
import OG.Layer4.Trajectory
import OG.Layer4.Build
import OG.Layer4.Positions
import OG.Layer4.Staircase
import OG.Layer4.Controls
import OG.Layer4.Vanishing
import OG.Layer4.RecordSum
import OG.Layer4.Monomials
import OG.Layer4.GridBridges
import OG.Layer4.PendantRecord
import OG.Layer4.LeadingDet
import OG.Layer4.LeadingMonomial

open BigOperators
namespace OG.L4

theorem exchange_xing {N : ℕ} (t : Matching N) (g : Fin (2 * N)) (h : t.partner g ≠ succ g) :
    (¬ crosses g (t.partner g) (succ g) (t.partner (succ g)) → xing (exchange t g) = xing t + 1) ∧
    (crosses g (t.partner g) (succ g) (t.partner (succ g)) → xing (exchange t g) + 1 = xing t) := by
  exact exchange_xing_candidate t g h

theorem staircase_build (N : ℕ) (hN : 2 ≤ N) :
    (staircase N).length = N.choose 2 ∧
    (∀ (m : ℕ) (hm : m < (staircase N).length),
      Legal (run (emptyMatching N) ((staircase N).take m)) (staircase N)[m]) ∧
    (∀ k ≤ N, (run (emptyMatching N) ((staircase N).take (k.choose 2))).encode = sigmaList N k) ∧
    run (emptyMatching N) (staircase N) = top N ∧
    (∀ m ≤ (staircase N).length, xing (run (emptyMatching N) ((staircase N).take m)) = m) := by
  exact ⟨staircase_length N, staircase_legal N, prefix_encode N, staircase_top N, staircase_xing N⟩

theorem build_consecutive {N : ℕ} (gs : List (Fin (2 * N))) (e : Fin (buildGraph N gs).edgeCount)
    (a b : Fin N) (ha : ((buildGraph N gs).ends e).1 = (buildGraph N gs).boundary a)
    (hb : ((buildGraph N gs).ends e).2 = (buildGraph N gs).boundary b) :
    b.val = (a.val + 1) % N ∨ a.val = (b.val + 1) % N := by
  exact build_consecutive_candidate gs e a b ha hb

theorem trajectory_transversal {N : ℕ} (gs : List (Fin (2 * N))) (htop : run (emptyMatching N) gs = top N)
    (j : Fin (2 * N)) (m : ℕ) (hm : m ≤ gs.length) :
    IsTransversal (run (emptyMatching N) (gs.take m)) (trajAt gs (facetSet N j) m) := by
  exact trajectory_transversal_candidate gs htop j m hm

theorem record_count {N : ℕ} (gs : List (Fin (2 * N))) (J : Finset (Fin (2 * N))) :
    ((record gs J).card : ℤ) - spikeCount gs = cValue gs J := by
  exact record_count_candidate gs J

theorem V_staircase (N : ℕ) (hN : 3 ≤ N) (j : Fin (2 * N)) (m : ℕ) (hm : m < (staircase N).length)
    (hsplit : Splits (trajAt (staircase N) (facetSet N j) (m + 1)) (staircase N)[m]) :
    ¬ IsBasis (run (emptyMatching N) ((staircase N).take m))
      (trajAt (staircase N) (facetSet N j) (m + 1)) := by
  exact V_staircase_candidate N hN j m hm hsplit

theorem cj_staircase (N : ℕ) (hN : 3 ≤ N) (j : Fin N) :
    cValue (staircase N) (cycInterval N j.val N) = (pairCount N j : ℤ) ∧
    pairCount N j = j.val / 2 + (N - j.val) / 2 := by
  exact cj_staircase_candidate N hN j

/-- prop:scalar-cN's count along B_n: v = sum of mu_p is the number of spike moves, and the sum of the r_e over the
    edges, that is the sum of |E_j| over j in [n], is C(n,2) + n v. -/
theorem record_sum (N : ℕ) (hN : 3 ≤ N) :
    spikeCount (staircase N) = vCount N ∧
    ∑ j : Fin N, (record (staircase N) (cycInterval N j.val N)).card = N.choose 2 + N * vCount N := by
  exact record_sum_candidate N hN

theorem staircase_positions (N : ℕ) (hN : 3 ≤ N) :
    (∀ j c, 1 ≤ j → j + 1 ≤ N → c ≤ min (N - 1 - j) (j - 1) →
      ∃ h : posE j c - 1 < (staircase N).length, ((staircase N)[posE j c - 1]).val = 2 * j - 1) ∧
    (∀ p c, 1 ≤ p → p ≤ N → c < mu N p →
      ∃ h : posS p c - 1 < (staircase N).length, ((staircase N)[posS p c - 1]).val = 2 * p - 2) ∧
    (∀ q, 1 ≤ q → q ≤ N.choose 2 →
      (∃ j c, 1 ≤ j ∧ j + 1 ≤ N ∧ c ≤ min (N - 1 - j) (j - 1) ∧ posE j c = q) ∨
      (∃ p c, 1 ≤ p ∧ p ≤ N ∧ c < mu N p ∧ posS p c = q)) := by
  exact staircase_positions_candidate N hN

theorem Z_monomials {N : ℕ} (hN : 2 ≤ N) (gs : List (Fin (2 * N))) (S : Finset (Fin N)) :
    Z (buildGraph N gs) (S.image (buildGraph N gs).boundary) = zFormula N gs S := by
  exact Z_monomials_candidate hN gs S

theorem leading_monomial (N : ℕ) (hN : 3 ≤ N) (k l : ℕ) (hk : 1 ≤ k) (hkl : k < l) (hl : l ≤ N) :
    let G := buildGraph N (staircase N)
    let f := Z G {G.boundary ⟨k - 1, by omega⟩, G.boundary ⟨l - 1, by omega⟩}
    ∃ m ∈ f.support, (∀ e, m e = if e.val + 1 ∈ rowSupport N k l then 1 else 0) ∧
      ∀ m' ∈ f.support, m' ≠ m → weight N m < weight N m' := by
  exact leading_monomial_candidate N hN k l hk hkl hl

theorem leading_matrix_det (N : ℕ) (hN : 3 ≤ N) : |(leadingMatrix N).det| = 2 ^ vCount N := by
  exact leading_matrix_det_candidate N hN

theorem staircase_bridges_pendant (N : ℕ) (hN : 3 ≤ N)
    (e : Fin (buildGraph N (staircase N)).edgeCount) (he : IsBridge (buildGraph N (staircase N)) e) :
    ∃ k : Fin N, (((buildGraph N (staircase N)).ends e).1 = (buildGraph N (staircase N)).boundary k ∨
        ((buildGraph N (staircase N)).ends e).2 = (buildGraph N (staircase N)).boundary k) ∧
      degree (buildGraph N (staircase N)) ((buildGraph N (staircase N)).boundary k) = 1 := by
  exact staircase_bridges_pendant_candidate N hN e he

theorem staircase_pendant_record (N : ℕ) (hN : 3 ≤ N)
    (e : Fin (buildGraph N (staircase N)).edgeCount) (k : Fin N)
    (hk : ((buildGraph N (staircase N)).ends e).1 = (buildGraph N (staircase N)).boundary k ∨
      ((buildGraph N (staircase N)).ends e).2 = (buildGraph N (staircase N)).boundary k)
    (hdeg : degree (buildGraph N (staircase N)) ((buildGraph N (staircase N)).boundary k) = 1) :
    (Finset.univ.filter fun j : Fin N =>
      e.val ∈ record (staircase N) (cycInterval N j.val N)).card = N - 1 := by
  exact staircase_pendant_record_candidate N hN e k hk hdeg

theorem exchange_partner_control :
    ¬ ∀ (t : Matching 1) (g : Fin 2), ¬ crosses g (t.partner g) (succ g) (t.partner (succ g)) →
      xing (exchange t g) = xing t + 1 := by
  exact pilot_exchange_partner_control

theorem staircase_swap_control :
    ¬ Legal (run (emptyMatching 3) (toGaps 3 [1])) (⟨2, by omega⟩ : Fin 6) := by
  exact pilot_staircase_swap_control

theorem V_after_control : ∃ (j : Fin 6) (m : ℕ) (hm : m < (staircase 3).length),
    Splits (trajAt (staircase 3) (facetSet 3 j) (m + 1)) (staircase 3)[m] ∧
    IsBasis (run (emptyMatching 3) ((staircase 3).take (m + 1))) (trajAt (staircase 3) (facetSet 3 j) (m + 1)) := by
  exact pilot_V_after_control

theorem V_arbitrary_control : ∃ (g : Fin (2 * 3)) (W : Finset (Fin (2 * 3))),
    Legal (exchange (top 3) g) g ∧ IsTransversal (top 3) W ∧ Splits W g ∧ IsBasis (exchange (top 3) g) W := by
  exact pilot_V_arbitrary_control

theorem cj_shift_control : cValue (staircase 4) (cycInterval 4 0 4) ≠ (pairCount 4 ⟨1, by omega⟩ : ℤ) := by
  exact pilot_cj_shift_control

theorem leading_level0_control : (leadingMatrixLevel0 4).det = 0 := by
  exact pilot_leading_level0_control

theorem prefix_bridge_control :
    ∃ e : Fin (buildGraph 4 ((staircase 4).take 4)).edgeCount,
      IsBridge (buildGraph 4 ((staircase 4).take 4)) e ∧
      ¬ ∃ k : Fin 4, (((buildGraph 4 ((staircase 4).take 4)).ends e).1 =
            (buildGraph 4 ((staircase 4).take 4)).boundary k ∨
          ((buildGraph 4 ((staircase 4).take 4)).ends e).2 = (buildGraph 4 ((staircase 4).take 4)).boundary k) ∧
        degree (buildGraph 4 ((staircase 4).take 4)) ((buildGraph 4 ((staircase 4).take 4)).boundary k) = 1 := by
  exact pilot_prefix_bridge_control

theorem consecutive_linear_control :
    ∃ (e : Fin (buildGraph 3 (toGaps 3 [5])).edgeCount) (a b : Fin 3),
      ((buildGraph 3 (toGaps 3 [5])).ends e).1 = (buildGraph 3 (toGaps 3 [5])).boundary a ∧
      ((buildGraph 3 (toGaps 3 [5])).ends e).2 = (buildGraph 3 (toGaps 3 [5])).boundary b ∧
      b.val ≠ a.val + 1 ∧ a.val ≠ b.val + 1 := by
  exact pilot_consecutive_linear_control

theorem transversal_top_control : ¬ IsTransversal (run (emptyMatching 2) []) (facetSet 2 0) := by
  exact pilot_transversal_top_control

theorem Z_monomials_loop_control :
    Z (buildGraph 1 (toGaps 1 [1])) ((∅ : Finset (Fin 1)).image (buildGraph 1 (toGaps 1 [1])).boundary) ≠
      zFormula 1 (toGaps 1 [1]) ∅ := by
  exact pilot_Z_monomials_loop_control

end OG.L4
