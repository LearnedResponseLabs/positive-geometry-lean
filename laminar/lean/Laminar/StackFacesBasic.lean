/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFacesDefs
import Laminar.SeparatorBoundary

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma hullGraph_adj_face (X : Config n k) (a b : Fin n) :
    (hullGraph X).Adj a b ↔ a ≠ b ∧ HullFaceIn X Finset.univ {a, b} := by
  simp only [hullGraph, SimpleGraph.fromRel_adj]
  rw [Finset.pair_comm b a, or_self]

lemma degreeReduces_neighbour {G : SimpleGraph (Fin n)} (hk : 1 ≤ k)
    {S : Finset (Fin n)} (h : DegreeReduces G k S) :
    ∀ a ∈ S, ∃ b ∈ S, G.Adj a b := by
  classical
  induction h with
  | @clique S hc he =>
    intro a ha
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (S.erase a).card by
      rw [Finset.card_erase_of_mem ha, hc]; omega)
    exact ⟨b, (Finset.mem_erase.mp hb).2, he a ha b (Finset.mem_erase.mp hb).2
      (Finset.mem_erase.mp hb).1.symm⟩
  | @delete S v hv hd h ih =>
    intro a ha
    by_cases hav : a = v
    · subst a
      have hn : Set.Nonempty {w | w ∈ S ∧ G.Adj v w} := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨b, hb, he⟩ := hn
      exact ⟨b, hb, he⟩
    · obtain ⟨b, hb, he⟩ := ih a (Finset.mem_erase.mpr ⟨hav, ha⟩)
      exact ⟨b, (Finset.mem_erase.mp hb).2, he⟩

lemma hullFace_pair_vertex (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X)
    {S : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b) (hf : HullFaceIn X S {a,b}) :
    X a ∉ convexHull ℝ (X '' (↑(S.erase a) : Set (Fin n))) := by
  classical
  obtain ⟨hsub, g, hz, hp⟩ := hf
  intro hh
  have hn : ∀ c ∈ S.erase a, 0 ≤ g (X c) := by
    intro c hc
    by_cases hcF : c ∈ ({a,b} : Finset (Fin n))
    · exact (hz c hcF).ge
    · exact (hp c (Finset.mem_erase.mp hc).2 hcF).le
  have hcut := hull_zero_cut X (S.erase a) g hn hh (hz a (by simp))
  have hsmall : (S.erase a).filter (fun c => g (X c) = 0) ⊆ {b} := by
    intro c hc
    obtain ⟨hcS, hc0⟩ := Finset.mem_filter.mp hc
    have hcF : c ∈ ({a,b} : Finset (Fin n)) := by
      by_contra h
      exact (hp c (Finset.mem_erase.mp hcS).2 h).ne' hc0
    simpa only [Finset.mem_insert, Finset.mem_singleton,
      (Finset.mem_erase.mp hcS).1, false_or] using hcF
  exact gp_not_mem_small_hull X hgp (T := {b}) (by simpa using hk)
    (by simpa using hab) (labels_hull_mono X hsmall hcut)

theorem stackedBoundary_convex (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X) (h : StackedBoundary X) :
    ConvexPosition X := by
  intro a
  obtain ⟨b, _, hb⟩ := degreeReduces_neighbour hk h a (Finset.mem_univ _)
  obtain ⟨hab, hf⟩ := (hullGraph_adj_face X a b).mp hb
  have he : (↑((Finset.univ : Finset (Fin n)).erase a) : Set (Fin n)) = {j | j ≠ a} := by
    ext j; simp
  rw [← he]
  exact hullFace_pair_vertex X hk hgp hab hf

end Laminar
