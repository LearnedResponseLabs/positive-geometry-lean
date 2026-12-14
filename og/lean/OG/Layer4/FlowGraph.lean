/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.FlowCharacterization
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

lemma build_boundary_val (N : ℕ) (gs : List (Fin (2*N))) (k : Fin N) :
    ((buildGraph N gs).boundary k).val = (buildState N gs).bd k := by
  have hs := build_ok N gs
  exact Nat.mod_eq_of_lt ((hs.bd_lt k).trans_le (le_max_left _ _))

lemma build_ends_val (N : ℕ) (gs : List (Fin (2*N))) (e : Fin (buildGraph N gs).edgeCount) :
    (((buildGraph N gs).ends e).1).val = ((buildState N gs).ends.getD e.val (0,0)).1 ∧
    (((buildGraph N gs).ends e).2).val = ((buildState N gs).ends.getD e.val (0,0)).2 := by
  have hs := build_ok N gs
  have he : e.val < (buildState N gs).ends.length := e.isLt
  have hm : (buildState N gs).ends.getD e.val (0,0) ∈ (buildState N gs).ends := by
    rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem _
  have ht := hs.ends_lt _ hm
  exact ⟨Nat.mod_eq_of_lt (ht.1.trans_le (le_max_left _ _)),Nat.mod_eq_of_lt (ht.2.trans_le (le_max_left _ _))⟩

lemma build_boundary_injective (N : ℕ) (gs : List (Fin (2*N))) :
    Function.Injective (buildGraph N gs).boundary := by
  intro a b hab
  have hv := congrArg Fin.val hab
  rw [build_boundary_val,build_boundary_val] at hv
  exact (build_ok N gs).bd_inj hv

lemma rawDegree_finite (N : ℕ) (gs : List (Fin (2*N)))
    (F : Finset (Fin (buildGraph N gs).edgeCount)) (v : Fin (buildGraph N gs).vertexCount) :
    rawDegree (buildState N gs).ends F v.val =
      ∑ e ∈ F, ((if ((buildGraph N gs).ends e).1 = v then 1 else 0)+
        (if ((buildGraph N gs).ends e).2 = v then 1 else 0)) := by
  apply Finset.sum_congr rfl
  intro e he
  have h1 : ((buildGraph N gs).ends e).1 = v ↔ ((buildState N gs).ends.getD e.val (0,0)).1 = v.val := by
    rw [← Fin.val_inj,(build_ends_val N gs e).1]
  have h2 : ((buildGraph N gs).ends e).2 = v ↔ ((buildState N gs).ends.getD e.val (0,0)).2 = v.val := by
    rw [← Fin.val_inj,(build_ends_val N gs e).2]
  simp only [h1,h2]

lemma build_image_mem (N : ℕ) (gs : List (Fin (2*N))) (S : Finset (Fin N))
    (v : Fin (buildGraph N gs).vertexCount) :
    v ∈ S.image (buildGraph N gs).boundary ↔ v.val ∈ S.image (buildState N gs).bd := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨k,hk,(build_boundary_val N gs k).symm⟩
  · rintro ⟨k,hk,he⟩
    exact ⟨k,hk,Fin.ext ((build_boundary_val N gs k).trans he)⟩

lemma build_boundary_parity (N : ℕ) (gs : List (Fin (2*N)))
    (F : Finset (Fin (buildGraph N gs).edgeCount)) (S : Finset (Fin N)) :
    oddVertices (buildGraph N gs) F = S.image (buildGraph N gs).boundary ↔
      BoundaryParity (buildState N gs).ends (buildState N gs).bd F S := by
  constructor
  · intro he v
    by_cases hv : v < (buildGraph N gs).vertexCount
    · let vf : Fin (buildGraph N gs).vertexCount := ⟨v,hv⟩
      have hh := Finset.ext_iff.mp he vf
      simp only [oddVertices,Finset.mem_filter,Finset.mem_univ,true_and] at hh
      rw [← rawDegree_finite,build_image_mem] at hh
      exact hh
    · have hs := build_ok N gs
      have hF : ∀ e ∈ F, e.val < (buildState N gs).ends.length := by intro e he; exact e.isLt
      have hne : ∀ xy ∈ (buildState N gs).ends, xy.1 ≠ v ∧ xy.2 ≠ v := by
        intro xy hxy
        have ht := hs.ends_lt xy hxy
        change ¬ v < max (buildState N gs).vertexCount 1 at hv
        constructor <;> omega
      have hz := rawDegree_zero _ F v hF hne
      have hn : v ∉ S.image (buildState N gs).bd := by
        intro h
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
        have hb := hs.bd_lt k
        change ¬ (buildState N gs).bd k < max (buildState N gs).vertexCount 1 at hv
        omega
      simp [hz,hn]
  · intro hp
    ext v
    simp only [oddVertices,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [← rawDegree_finite,build_image_mem]
    exact hp v.val

lemma subgraph_choices {N : ℕ} (hN : 2 ≤ N) (gs : List (Fin (2*N)))
    (F : Finset (Fin (buildGraph N gs).edgeCount)) (S : Finset (Fin N)) :
    oddVertices (buildGraph N gs) F = S.image (buildGraph N gs).boundary ↔
      labelsOdd gs (edgeMoves gs F) = S ∧ SpikeForced gs F := by
  rw [build_boundary_parity]
  apply flow_choices hN gs F S
  · rw [build_edgeCount]
  · intro e he; exact lt_of_lt_of_eq e.isLt (build_edgeCount N gs)

end OG.L4
