/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.RowCost
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace OG.L4

abbrev GridVertex (N : ℕ) := Σ p : Fin N, Fin (mu N (p.val+1)+1)

def gridVertexMap (N : ℕ) (v : GridVertex N) : Fin (stGraph N).vertexCount := gridV N (v.1.val+1) v.2.val

lemma gridVertexMap_injective (N : ℕ) : Function.Injective (gridVertexMap N) := by
  intro v w he
  have hi := gridV_injective N (v.1.val+1) v.2.val (w.1.val+1) w.2.val
    (by omega) (by have := v.1.isLt; omega) (by have := v.2.isLt; omega)
    (by omega) (by have := w.1.isLt; omega) (by have := w.2.isLt; omega) he
  have hp : v.1=w.1 := Fin.ext (by omega)
  apply Sigma.ext hp
  exact (Fin.heq_ext_iff (congrArg (fun p : Fin N => mu N (p.val+1)+1) hp)).mpr hi.2

def vertexPhi {N : ℕ} (r : GridPair N) : Fin (stGraph N).vertexCount → ℤ :=
  Function.extend (gridVertexMap N) (fun v => candidatePhi r (v.1.val+1) v.2.val) (fun _ => 0)

lemma vertexPhi_gridV {N : ℕ} (r : GridPair N) (p c : ℕ) (hp : 1 ≤ p) (hpN : p ≤ N) (hc : c ≤ mu N p) :
    vertexPhi r (gridV N p c)=candidatePhi r p c := by
  let v : GridVertex N := ⟨⟨p-1,by omega⟩,⟨c,by simpa only [Fin.val_mk,Nat.sub_add_cancel hp] using Nat.lt_succ_of_le hc⟩⟩
  have hh := (gridVertexMap_injective N).extend_apply
    (fun v => candidatePhi r (v.1.val+1) v.2.val) (fun _ => 0) v
  have he : p-1+1=p := by omega
  simpa only [vertexPhi,gridVertexMap,v,he] using hh

lemma moveEdge_mem_rowEdges {N : ℕ} (hN : 3 ≤ N) (r : GridPair N) (m : GridMove N) :
    moveEdge hN m ∈ rowEdges hN r ↔ movePos m ∈ rowSupport N r.k r.l := by
  simp only [rowEdges,Finset.mem_image,(moveEdge_injective hN).eq_iff]
  constructor
  · rintro ⟨q,hq,rfl⟩; exact (Finset.mem_filter.mp hq).2
  · intro hm; exact ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,rfl⟩

lemma vertexPhi_jump_bounds {N : ℕ} (hN : 3 ≤ N) (r : GridPair N) (e : Fin (stGraph N).edgeCount) :
    potentialJump (vertexPhi r ((stGraph N).ends e).1) (vertexPhi r ((stGraph N).ends e).2) ≤ weightK N+(e.val+1) ∧
    (e ∉ rowEdges hN r →
      potentialJump (vertexPhi r ((stGraph N).ends e).1) (vertexPhi r ((stGraph N).ends e).2) < weightK N+(e.val+1)) := by
  obtain ⟨m,rfl⟩ := moveEdge_surjective hN e
  have hv := move_vertex_bounds m
  rw [moveEdge_ends,vertexPhi_gridV r m.p m.c hv.1 hv.2.1 hv.2.2.1,
    vertexPhi_gridV r (moveEndP m) (moveEndC m) hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2,moveEdge_pos]
  cases hs : m.spike
  · have hb := moveE_bounds m hs
    have hd := gridPhi_E_bounds hN r (rowAnchor r) m.p m.c (rowUp r) m.hp hb.1 hb.2
    simp only [moveEndP,moveEndC,movePos,hs,Bool.false_eq_true,↓reduceIte,Nat.add_zero,candidatePhi]
    constructor
    · exact jump_le_of_diff _ _ _ hd.1.1 hd.1.2
    · intro hne
      rw [moveEdge_mem_rowEdges hN r m,mem_rowSupport_move hN r m] at hne
      simp only [hs,Bool.false_eq_true,↓reduceIte] at hne
      have hbad : ¬ (m.c=rowLevel r ∧ r.k ≤ m.p ∧ m.p < r.l) := by unfold rowLevel; tauto
      exact jump_lt_of_diff _ _ _ (hd.2 hbad).1 (hd.2 hbad).2
  · have hb := moveS_bounds m hs
    have hd := gridPhi_S_bounds hN r (rowAnchor r) m.p m.c (rowUp r) m.hp hb.1 hb.2 (rowAnchor_bounds r).2
    simp only [moveEndP,moveEndC,movePos,hs,↓reduceIte,Nat.add_zero,candidatePhi]
    constructor
    · exact jump_le_of_diff _ _ _ hd.1.1 hd.1.2
    · intro hne
      rw [moveEdge_mem_rowEdges hN r m,mem_rowSupport_move hN r m] at hne
      simp only [hs,↓reduceIte] at hne
      change ¬ ((m.p=r.k ∨ m.p=r.l) ∧ rowLevel r ≤ m.c) at hne
      rw [row_spike_anchor r m.p m.c hb.2] at hne
      exact jump_lt_of_diff _ _ _ (hd.2 hne).1 (hd.2 hne).2

end OG.L4
