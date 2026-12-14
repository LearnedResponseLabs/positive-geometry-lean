/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFacesReduction
import Laminar.StackFacesCap

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

lemma stackFaces_reduce_stacking (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (h : DegreeReduces G k S)
    (hc : ∀ a ∈ S, X a ∉ convexHull ℝ (X '' (↑(S.erase a) : Set (Fin n))))
    (he : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b ↔ a ≠ b ∧ HullFaceIn X S {a,b}) :
    ∃ K : Finset (Finset (Fin n)), Stacking X S K := by
  classical
  induction h with
  | clique hcard _ => exact ⟨_, Stacking.simplex hcard⟩
  | @delete S v hv hd hred ih =>
    have hcOld := stackFaces_reduce_card hred
    have hcS : k + 2 ≤ S.card := by
      rw [Finset.card_erase_of_mem hv] at hcOld
      omega
    let N := S.filter fun w => G.Adj v w
    have hset : {w | w ∈ S ∧ G.Adj v w} = (N : Set (Fin n)) := by ext w; simp [N]
    have hcard : N.card = k := by simpa only [hset, Set.ncard_coe_finset] using hd
    have hN : ∀ w, w ∈ N ↔ w ∈ S ∧ w ≠ v ∧ HullFaceIn X S {v,w} := by
      intro w
      simp only [N, Finset.mem_filter]
      constructor
      · rintro ⟨hw, hadj⟩
        have hh := (he v hv w hw).mp hadj
        exact ⟨hw, hh.1.symm, hh.2⟩
      · rintro ⟨hw, hwv, hf⟩
        exact ⟨hw, (he v hv w hw).mpr ⟨hwv.symm, hf⟩⟩
    have hb := beyondOnly_of_degree X (by omega) hgp hv hcS hc hN hcard
    have hS : insert v (S.erase v) = S := Finset.insert_erase hv
    have heOld : ∀ a ∈ S.erase v, ∀ b ∈ S.erase v,
        G.Adj a b ↔ a ≠ b ∧ HullFaceIn X (S.erase v) {a,b} := by
      intro a ha b hbb
      rw [he a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hbb).2]
      have hh := stackFaces_pair_old X hk hgp hcOld (Finset.notMem_erase v S) hb ha hbb
      rw [hS] at hh
      rw [hh]
    have hcOld' : ∀ a ∈ S.erase v,
        X a ∉ convexHull ℝ (X '' (↑((S.erase v).erase a) : Set (Fin n))) := by
      intro a ha hh
      apply hc a (Finset.mem_erase.mp ha).2
      exact labels_hull_mono X (fun b hb => Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hb).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2⟩) hh
    obtain ⟨K, hK⟩ := ih hcOld' heOld
    exact ⟨_, hS ▸ Stacking.stack hK (Finset.notMem_erase v S) hb⟩

theorem stacking_of_stackedBoundary (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    (h : StackedBoundary X) : ∃ K : Finset (Finset (Fin n)), Stacking X Finset.univ K := by
  have hc := stackedBoundary_convex X (by omega) hgp h
  apply stackFaces_reduce_stacking X hk hgp h ?_ (fun a _ b _ => hullGraph_adj_face X a b)
  intro a _
  have he : (↑((Finset.univ : Finset (Fin n)).erase a) : Set (Fin n)) = {j | j ≠ a} := by
    ext j; simp
  rw [he]
  exact hc a

theorem stacking_iff_stackedBoundary (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) :
    (∃ K : Finset (Finset (Fin n)), Stacking X Finset.univ K) ↔ ConvexPosition X ∧ StackedBoundary X := by
  constructor
  · rintro ⟨K, hK⟩
    have h := stackedBoundary_of_stacking X hk hgp hK
    exact ⟨stackedBoundary_convex X (by omega) hgp h, h⟩
  · intro h
    exact stacking_of_stackedBoundary X hk hgp h.2

end Laminar
