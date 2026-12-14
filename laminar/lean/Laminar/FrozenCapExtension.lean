/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenFacetExtension
noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma frozen_uncapped_supporting (X : Config n k) {S F G : Finset (Fin n)} {p : Fin n}
    (hb : BeyondOnly X S F p) (hG : SupportingIn X S G) (hne : G ≠ F) :
    SupportingIn X (insert p S) G := by
  obtain ⟨hGS, hcard, g, hg, hgp⟩ := hG
  refine ⟨hGS.trans (Finset.subset_insert _ _), hcard, g, hg, ?_⟩
  intro a ha hna
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hb.2.2 G ⟨hGS,hcard,g,hg,hgp⟩ hne g hg hgp
  · exact hgp a ha hna

end Laminar
