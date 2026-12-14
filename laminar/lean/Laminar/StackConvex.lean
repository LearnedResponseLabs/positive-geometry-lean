/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFill

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma stacking_vertices (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X)
    {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : Stacking X S K) :
    ∀ a ∈ S, X a ∉ convexHull ℝ (X '' (↑(S.erase a) : Set (Fin n))) := by
  classical
  induction h with
  | simplex hc =>
    intro a ha
    exact gp_not_mem_small_hull X hgp (by rw [Finset.card_erase_of_mem ha, hc]; omega) (by simp)
  | @stack S F K p h hp hb ih =>
    obtain ⟨g, hw, hleft, hright, hsec⟩ := beyond_cut X hgp (stacking_card_lower X h) hp hb
    have hs := (separatingIn_iff_section X hk hgp hw).mpr hsec
    intro a ha
    rcases Finset.mem_insert.mp ha with he | ha
    · subst a
      apply child_vertex_parent X hgp (splitWitness_neg X hw) hs
        (by rw [hright]; exact Finset.mem_insert_self _ _) ?_
      rw [hright]
      exact gp_not_mem_small_hull X hgp (by
        rw [Finset.card_erase_of_mem (Finset.mem_insert_self _ _),
          Finset.card_insert_of_notMem (fun h => hp (hb.1.1 h)), hb.1.2.1]; omega) (by simp)
    · exact child_vertex_parent X hgp hw hs (hleft.symm ▸ ha) (by simpa only [hleft] using ih a ha)

theorem stacking_convex (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (h : Stacking X Finset.univ K) : ConvexPosition X := by
  intro a
  have he : (↑((Finset.univ : Finset (Fin n)).erase a) : Set (Fin n)) = {j | j ≠ a} := by
    ext j; simp
  rw [← he]
  exact stacking_vertices X hk hgp h a (Finset.mem_univ _)

end Laminar
