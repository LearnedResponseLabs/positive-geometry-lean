/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFacesGraph

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

lemma stackFaces_stacking_reduce (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : Stacking X S K)
    (G : SimpleGraph (Fin n))
    (he : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b ↔ a ≠ b ∧ HullFaceIn X S {a,b}) : DegreeReduces G k S := by
  classical
  induction h with
  | @simplex S hc =>
    apply DegreeReduces.clique hc
    intro a ha b hb hab
    exact (he a ha b hb).mpr ⟨hab, hullFace_small X hgp hc.le
      (by simp [Finset.insert_subset_iff, ha, hb])⟩
  | @stack S F K p h hp hb ih =>
    have hc := stacking_card_lower X h
    have heOld : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b ↔ a ≠ b ∧ HullFaceIn X S {a,b} := by
      intro a ha b hbb
      rw [he a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hbb),
        stackFaces_pair_old X hk hgp hc hp hb ha hbb]
    have hr := ih heOld
    apply DegreeReduces.delete (Finset.mem_insert_self _ _)
    · have heSet : {w | w ∈ insert p S ∧ G.Adj p w} = (F : Set (Fin n)) := by
        ext w
        change (w ∈ insert p S ∧ G.Adj p w) ↔ w ∈ F
        constructor
        · rintro ⟨hw, hadj⟩
          obtain ⟨hpw, hface⟩ := (he p (Finset.mem_insert_self _ _) w hw).mp hadj
          rcases (stackFaces_pair_insert X hk hgp hc hp hb).mp hface with hold | hnew
          · exact False.elim (hp (hold.1 (by simp)))
          · exact (Finset.mem_insert.mp (hnew (by simp))).resolve_left hpw.symm
        · intro hw
          have hwS := hb.1.1 hw
          refine ⟨Finset.mem_insert_of_mem hwS, (he p (Finset.mem_insert_self _ _) w
            (Finset.mem_insert_of_mem hwS)).mpr ⟨?_, ?_⟩⟩
          · intro h; exact hp (h.symm ▸ hwS)
          · exact stackFaces_pair_in_new X hk hgp hc hp hb (by simp [Finset.insert_subset_iff, hw])
      rw [heSet, Set.ncard_coe_finset, hb.1.2.1]
    · simpa [Finset.erase_insert, hp] using hr

theorem stackedBoundary_of_stacking (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (h : Stacking X Finset.univ K) : StackedBoundary X := by
  exact stackFaces_stacking_reduce X hk hgp h (hullGraph X)
    (fun a _ b _ => hullGraph_adj_face X a b)

lemma stackFaces_reduce_card {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (h : DegreeReduces G k S) : k + 1 ≤ S.card := by
  induction h with
  | clique hc _ => omega
  | @delete S v hv _ _ ih =>
    rw [Finset.card_erase_of_mem hv] at ih
    omega

end Laminar
