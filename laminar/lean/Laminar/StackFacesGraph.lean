/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFacesStacking

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

lemma stackFaces_pair_in_new (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} {p a b : Fin n} (hc : k + 1 ≤ S.card)
    (hp : p ∉ S) (hb : BeyondOnly X S F p) (hab : ({a,b} : Finset (Fin n)) ⊆ insert p F) :
    HullFaceIn X (insert p S) {a,b} := by
  classical
  obtain ⟨u, huF, hun⟩ : ∃ u ∈ F, u ∉ ({a,b} : Finset (Fin n)) := by
    by_contra! h
    have hh := Finset.card_le_card h
    have hc2 : ({a,b} : Finset (Fin n)).card ≤ 2 := by by_cases he : a = b <;> simp [he]
    rw [hb.1.2.1] at hh
    omega
  have hH := stackFaces_new_facet X hgp hc hp hb huF
  apply hullFace_subface X hgp ((hullFace_supporting X hH.2.1).mpr hH) (by rw [hH.2.1]; omega)
  intro c hcc
  rcases Finset.mem_insert.mp (hab hcc) with rfl | hcF
  · simp
  · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun he => hun (he ▸ hcc), hcF⟩)

lemma stackFaces_pair_insert (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} {p a b : Fin n} (hc : k + 1 ≤ S.card)
    (hp : p ∉ S) (hb : BeyondOnly X S F p) :
    HullFaceIn X (insert p S) {a,b} ↔ HullFaceIn X S {a,b} ∨ ({a,b} : Finset (Fin n)) ⊆ insert p F := by
  classical
  have hc2 : ({a,b} : Finset (Fin n)).card ≤ k := (show ({a,b} : Finset (Fin n)).card ≤ 2 by by_cases he : a = b <;> simp [he]).trans (by omega)
  constructor
  · intro hab
    obtain ⟨H, hH, hsub⟩ := hullFace_subset_facet X hgp (by
      rw [Finset.card_insert_of_notMem hp]; omega) hab hc2
    rcases (stackFaces_supporting_insert X hgp hc hp hb H).mp hH with hH | hH
    · exact Or.inl (hullFace_subface X hgp ((hullFace_supporting X hH.2.1.2.1).mpr hH.2.1)
        (by rw [hH.2.1.2.1]; omega) hsub)
    · exact Or.inr (hsub.trans hH.2.1)
  · rintro (hab | hab)
    · obtain ⟨H, hH, hsub⟩ := hullFace_subset_facet X hgp (by omega) hab hc2
      by_cases hHF : H = F
      · exact stackFaces_pair_in_new X hk hgp hc hp hb (hsub.trans (hHF ▸ Finset.subset_insert _ _))
      · have hpH : p ∉ H := fun he => hp (hH.1 he)
        have hH' := (stackFaces_supporting_insert X hgp hc hp hb H).mpr (Or.inl ⟨hpH, hH, hHF⟩)
        exact hullFace_subface X hgp ((hullFace_supporting X hH'.2.1).mpr hH')
          (by rw [hH'.2.1]; omega) hsub
    · exact stackFaces_pair_in_new X hk hgp hc hp hb hab

lemma stackFaces_pair_old (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} {p a b : Fin n} (hc : k + 1 ≤ S.card)
    (hp : p ∉ S) (hb : BeyondOnly X S F p) (ha : a ∈ S) (hbb : b ∈ S) :
    HullFaceIn X (insert p S) {a,b} ↔ HullFaceIn X S {a,b} := by
  rw [stackFaces_pair_insert X hk hgp hc hp hb]
  constructor
  · rintro (h | h)
    · exact h
    · apply hullFace_subface X hgp ((hullFace_supporting X hb.1.2.1).mpr hb.1) (by rw [hb.1.2.1]; omega)
      intro c hc
      have hcS : c ∈ S := (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hbb⟩) hc
      exact (Finset.mem_insert.mp (h hc)).resolve_left (fun he => hp (he ▸ hcS))
  · exact Or.inl

lemma stackFaces_stacking_pairs (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : Stacking X S K) (a b : Fin n) :
    HullFaceIn X S {a,b} ↔ ∃ s ∈ K, a ∈ s ∧ b ∈ s := by
  classical
  induction h with
  | @simplex S hc =>
    simp only [Finset.mem_singleton, exists_eq_left]
    constructor
    · intro h; exact ⟨h.1 (by simp), h.1 (by simp)⟩
    · intro h
      exact hullFace_small X hgp hc.le (by simp [Finset.insert_subset_iff, h.1, h.2])
  | @stack S F K p h hp hb ih =>
    rw [stackFaces_pair_insert X hk hgp (stacking_card_lower X h) hp hb, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    exact or_comm

theorem stacking_graph (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (h : Stacking X Finset.univ K) (a b : Fin n) :
    (hullGraph X).Adj a b ↔ a ≠ b ∧ ∃ s ∈ K, a ∈ s ∧ b ∈ s := by
  rw [hullGraph_adj_face, stackFaces_stacking_pairs X hk hgp h]

end Laminar
