/- SPDX-License-Identifier: Apache-2.0
   Additive frozen target. P1 and the independent full-interval pretest precede this freeze. -/
import OG.GammaDefs
namespace OG

theorem gamma_connected_small (N : ℕ) (hlo : 1 ≤ N) (hhi : N ≤ 4)
    (sigma tau : Matching N) (h : UncrossLE sigma tau) : GammaConnected sigma tau := by sorry
end OG
