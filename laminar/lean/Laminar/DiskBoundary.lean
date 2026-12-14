/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskCombinatorics

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma disk_pair_union {A B F : Finset (Fin n)} (hA : A.card = 2) (hB : B.card = 2)
    (hF : F.card = 3) (hAF : A ⊆ F) (hBF : B ⊆ F) (hne : A ≠ B) : A ∪ B = F := by
  apply Finset.eq_of_subset_of_card_le (Finset.union_subset hAF hBF)
  have hlt : A.card < (A ∪ B).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_union_left, ?_⟩
    intro he
    have hBA : B ⊆ A := he.symm ▸ Finset.subset_union_right
    exact hne (Finset.eq_of_subset_of_card_le hBA (by omega)).symm
  omega

/-- A hull facet has one other mixed edge at each of its mixed edges. -/
lemma disk_facet_partner {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K)
    {c : Fin n → Bool} (hc : Balanced K c) {F e : Finset (Fin n)}
    (hF : F ∈ boundaryFaces K) (he : e ∈ mixedEdges K c) (heF : e ⊆ F) :
    ∃! e', e' ∈ mixedEdges K c ∧ e' ⊆ F ∧ e' ≠ e ∧ e ∪ e' = F := by
  obtain ⟨A,B,hAB,hset⟩ := Set.ncard_eq_two.mp (boundaryFace_mixed_ncard h hc hF)
  have hAm : A ∈ mixedEdges K c ∧ A ⊆ F := by
    change A ∈ {e | e ∈ mixedEdges K c ∧ e ⊆ F}
    rw [hset]
    simp
  have hBm : B ∈ mixedEdges K c ∧ B ⊆ F := by
    change B ∈ {e | e ∈ mixedEdges K c ∧ e ⊆ F}
    rw [hset]
    simp
  have hm : e = A ∨ e = B := by
    have hh : e ∈ {e | e ∈ mixedEdges K c ∧ e ⊆ F} := ⟨he,heF⟩
    rw [hset] at hh
    simpa using hh
  rcases hm with rfl | rfl
  · refine ⟨B, ⟨hBm.1,hBm.2,hAB.symm,
      disk_pair_union he.1 hBm.1.1 hF.1 heF hBm.2 hAB⟩, ?_⟩
    intro D hD
    have hh : D ∈ {e | e ∈ mixedEdges K c ∧ e ⊆ F} := ⟨hD.1,hD.2.1⟩
    rw [hset] at hh
    exact (Set.mem_insert_iff.mp hh).resolve_left hD.2.2.1
  · refine ⟨A, ⟨hAm.1,hAm.2,hAB,
      disk_pair_union he.1 hAm.1.1 hF.1 heF hAm.2 hAB.symm⟩, ?_⟩
    intro D hD
    have hh : D ∈ {e | e ∈ mixedEdges K c ∧ e ⊆ F} := ⟨hD.1,hD.2.1⟩
    rw [hset] at hh
    exact (Set.mem_insert_iff.mp hh).resolve_right hD.2.2.1

end Laminar
