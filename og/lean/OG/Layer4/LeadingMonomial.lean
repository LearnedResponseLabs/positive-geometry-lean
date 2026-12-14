/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.VertexPotential
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

lemma rowEnds_ne {N : ℕ} (r : GridPair N) : gridV N r.k (mu N r.k) ≠ gridV N r.l (mu N r.l) := by
  intro he
  have hi := gridV_injective N r.k (mu N r.k) r.l (mu N r.l) r.hk (by have := r.hkl; have := r.hl; omega)
    (le_refl _) (by have := r.hk; have := r.hkl; omega) r.hl (le_refl _) he
  have := r.hkl
  omega

lemma rowEdges_unique_minimum {N : ℕ} (hN : 3 ≤ N) (r : GridPair N)
    (F : Finset (Fin (stGraph N).edgeCount))
    (hodd : oddVertices (stGraph N) F={gridV N r.k (mu N r.k),gridV N r.l (mu N r.l)})
    (hne : F ≠ rowEdges hN r) :
    (∑ e ∈ rowEdges hN r, (weightK N+(e.val+1))) < ∑ e ∈ F, (weightK N+(e.val+1)) := by
  let a := gridV N r.k (mu N r.k)
  let b := gridV N r.l (mu N r.l)
  let P := fun v => vertexPhi r v-vertexPhi r a
  let W := fun e : Fin (stGraph N).edgeCount => weightK N+(e.val+1)
  let d := ∑ e ∈ rowEdges hN r, W e
  apply unique_cut_minimum (stGraph N) (rowEdges hN r) a b (rowEnds_ne r) P W d _ _ rfl _ _ _ F hodd hne
  · simp [P]
  · dsimp only [P,a,b]
    rw [vertexPhi_gridV r r.l (mu N r.l) (by have := r.hk; have := r.hkl; omega) r.hl (le_refl _),
      vertexPhi_gridV r r.k (mu N r.k) r.hk (by have := r.hkl; have := r.hl; omega) (le_refl _)]
    exact candidatePhi_difference hN r
  · intro e
    dsimp only [W,weightK]
    omega
  · intro e
    dsimp only [P]
    rw [potentialJump_translate]
    exact (vertexPhi_jump_bounds hN r e).1
  · intro e he
    dsimp only [P]
    rw [potentialJump_translate]
    exact (vertexPhi_jump_bounds hN r e).2 he

lemma rowEdges_mem {N : ℕ} (hN : 3 ≤ N) (r : GridPair N) (e : Fin (stGraph N).edgeCount) :
    e ∈ rowEdges hN r ↔ e.val+1 ∈ rowSupport N r.k r.l := by
  obtain ⟨m,rfl⟩ := moveEdge_surjective hN e
  rw [moveEdge_mem_rowEdges,moveEdge_pos]

lemma leading_monomial_candidate (N : ℕ) (hN : 3 ≤ N) (k l : ℕ) (hk : 1 ≤ k) (hkl : k < l) (hl : l ≤ N) :
    let G := buildGraph N (staircase N)
    let f := Z G {G.boundary ⟨k - 1, by omega⟩, G.boundary ⟨l - 1, by omega⟩}
    ∃ m ∈ f.support, (∀ e, m e = if e.val + 1 ∈ rowSupport N k l then 1 else 0) ∧
      ∀ m' ∈ f.support, m' ≠ m → weight N m < weight N m' := by
  let r : GridPair N := ⟨k,l,hk,hkl,hl⟩
  have hL : 1 ≤ l := by omega
  have hbK : (stGraph N).boundary ⟨k-1,by omega⟩=gridV N k (mu N k) := by
    simpa only [Fin.val_mk,Nat.sub_add_cancel hk] using boundary_gridV N (⟨k-1,by omega⟩ : Fin N)
  have hbL : (stGraph N).boundary ⟨l-1,by omega⟩=gridV N l (mu N l) := by
    simpa only [Fin.val_mk,Nat.sub_add_cancel hL] using boundary_gridV N (⟨l-1,by omega⟩ : Fin N)
  dsimp only
  rw [hbK,hbL]
  refine ⟨edgeExponent (rowEdges hN r),Z_support_edgeExponent _ _ _ (rowEdges_odd hN r),?_,?_⟩
  · intro e
    rw [edgeExponent_apply]
    simp only [rowEdges_mem hN r]
    rfl
  · intro m hm hne
    obtain ⟨F,hF,he⟩ := Z_support_exists (stGraph N) _ m hm
    subst m
    have hneq : F ≠ rowEdges hN r := by intro he; subst F; exact hne rfl
    rw [weight_edgeExponent,weight_edgeExponent]
    exact rowEdges_unique_minimum hN r F hF hneq

end OG.L4
