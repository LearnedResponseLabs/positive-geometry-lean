/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenCertificates
noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

lemma frozen_attach_cap (X : Config n k) {C A B τ : Finset (Fin n)}
    {inh inhA T Sp : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g)
    (hleft : childPts X C τ g = A) (hright : childPts X C τ (-g) = B)
    (hi : childInh X C inh τ g = inhA)
    (hsec : convexHull ℝ (X '' (C : Set (Fin n))) ∩ {y | g y = 0} =
      convexHull ℝ (X '' (τ : Set (Fin n))))
    (hB : B.card ≤ k + 1) (ht : Tiling X A inhA T Sp) (hf : Fills X A T) :
    Tiling X C inh (T ∪ {B}) (insert τ Sp) ∧ Fills X C (T ∪ {B}) := by
  have htleft : Tiling X (childPts X C τ g) (childInh X C inh τ g) T Sp := by
    rwa [hleft, hi]
  have htright := Tiling.leaf (terminal_of_card_le X (C := childPts X C τ (-g))
    (childInh X C inh τ (-g)) (by rwa [hright]))
  refine ⟨?_, ?_⟩
  · simpa only [hright, Finset.union_empty] using Tiling.split hw htleft htright
  · have hcov := (section_iff_cover X (splitWitness_empty X hw)).mp hsec
    rw [hleft, hright] at hcov
    exact fills_union X hf (fills_leaf X B) hcov

end Laminar
