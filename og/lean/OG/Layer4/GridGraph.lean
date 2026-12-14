/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.LayeredEdges
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

abbrev stGraph (N : ℕ) := buildGraph N (staircase N)

lemma st_vertices (N : ℕ) (hN : 1 ≤ N) : (stGraph N).vertexCount = N+vCount N := by
  have hs := (staircase_state_start N N (le_refl _)).1
  rw [← staircase_length,List.take_length] at hs
  change max (buildState N (staircase N)).vertexCount 1 = _
  rw [hs,max_eq_left (by omega)]

lemma st_edges (N : ℕ) : (stGraph N).edgeCount = N.choose 2 := by
  have h := fold_ends_length (staircase N) (startState N)
  simpa [stGraph,buildGraph,buildState,startState,staircase_length] using h

def gridV (N p c : ℕ) : Fin (stGraph N).vertexCount :=
  ⟨vertexId N p c % (stGraph N).vertexCount, Nat.mod_lt _ (by
    change 0 < max _ 1; omega)⟩

lemma gridV_val (N p c : ℕ) (hp : 1 ≤ p) (hpN : p ≤ N) (hc : c ≤ mu N p) :
    (gridV N p c).val = vertexId N p c := by
  change vertexId N p c % (stGraph N).vertexCount = vertexId N p c
  rw [st_vertices N (by omega),Nat.mod_eq_of_lt (vertexId_bound N p c hp hpN hc)]

lemma gridV_injective (N p c q d : ℕ) (hp : 1 ≤ p) (hpN : p ≤ N) (hc : c ≤ mu N p)
    (hq : 1 ≤ q) (hqN : q ≤ N) (hd : d ≤ mu N q)
    (he : gridV N p c = gridV N q d) : p=q ∧ c=d := by
  have hh := congrArg Fin.val he
  rw [gridV_val N p c hp hpN hc,gridV_val N q d hq hqN hd] at hh
  exact vertexId_injective N p c q d hp hpN hc hq hqN hd hh

lemma boundary_gridV (N : ℕ) (k : Fin N) :
    (stGraph N).boundary k = gridV N (k.val+1) (mu N (k.val+1)) := by
  apply Fin.ext
  rw [staircase_boundary_id,gridV_val N _ _ (by omega) (by omega) (le_refl _)]

lemma edgeE_exists (N j c : ℕ) (hN : 3 ≤ N) (hj : 1 ≤ j) (hjN : j+1 ≤ N)
    (hc : c ≤ min (N-1-j) (j-1)) :
    ∃ e : Fin (stGraph N).edgeCount, e.val+1=posE j c ∧
      (stGraph N).ends e = (gridV N j c,gridV N (j+1) c) := by
  obtain ⟨hm,hg⟩ := (staircase_positions_candidate N hN).1 j c hj hjN hc
  have hp : 1 ≤ posE j c := by unfold posE; omega
  have hb : posE j c-1 < (stGraph N).edgeCount := by rw [st_edges,← staircase_length]; exact hm
  refine ⟨⟨posE j c-1,hb⟩,by dsimp only [Fin.val_mk]; omega,?_⟩
  apply Prod.ext <;> apply Fin.ext
  · rw [(build_ends_val N (staircase N) _).1,staircase_endsE N j c hj hjN hc]
    exact (gridV_val N j c hj (by omega) (by unfold mu; omega)).symm
  · rw [(build_ends_val N (staircase N) _).2,staircase_endsE N j c hj hjN hc]
    exact (gridV_val N (j+1) c (by omega) hjN (by unfold mu; omega)).symm

lemma edgeS_exists (N p c : ℕ) (hN : 3 ≤ N) (hp : 1 ≤ p) (hpN : p ≤ N) (hc : c < mu N p) :
    ∃ e : Fin (stGraph N).edgeCount, e.val+1=posS p c ∧
      (stGraph N).ends e = (gridV N p c,gridV N p (c+1)) := by
  obtain ⟨hm,hg⟩ := (staircase_positions_candidate N hN).2.1 p c hp hpN hc
  have hp' : 1 ≤ posS p c := by unfold posS; omega
  have hb : posS p c-1 < (stGraph N).edgeCount := by rw [st_edges,← staircase_length]; exact hm
  refine ⟨⟨posS p c-1,hb⟩,by dsimp only [Fin.val_mk]; omega,?_⟩
  apply Prod.ext <;> apply Fin.ext
  · rw [(build_ends_val N (staircase N) _).1,staircase_endsS N p c hp hpN hc]
    exact (gridV_val N p c hp hpN hc.le).symm
  · rw [(build_ends_val N (staircase N) _).2,staircase_endsS N p c hp hpN hc]
    exact (gridV_val N p (c+1) hp hpN (by omega)).symm

lemma edge_grid_cases (N : ℕ) (hN : 3 ≤ N) (e : Fin (stGraph N).edgeCount) :
    (∃ j c, 1 ≤ j ∧ j+1 ≤ N ∧ c ≤ min (N-1-j) (j-1) ∧ e.val+1=posE j c ∧
      (stGraph N).ends e = (gridV N j c,gridV N (j+1) c)) ∨
    (∃ p c, 1 ≤ p ∧ p ≤ N ∧ c < mu N p ∧ e.val+1=posS p c ∧
      (stGraph N).ends e = (gridV N p c,gridV N p (c+1))) := by
  have he : e.val < N.choose 2 := by
    have := e.isLt
    have := st_edges N
    omega
  rcases (staircase_positions_candidate N hN).2.2 (e.val+1) (by omega) (by omega) with hh | hh
  · obtain ⟨j,c,hj,hjN,hc,hpos⟩ := hh
    obtain ⟨f,hf,hends⟩ := edgeE_exists N j c hN hj hjN hc
    have hfe : f=e := by apply Fin.ext; omega
    subst f
    exact Or.inl ⟨j,c,hj,hjN,hc,hpos.symm,hends⟩
  · obtain ⟨p,c,hp,hpN,hc,hpos⟩ := hh
    obtain ⟨f,hf,hends⟩ := edgeS_exists N p c hN hp hpN hc
    have hfe : f=e := by apply Fin.ext; omega
    subst f
    exact Or.inr ⟨p,c,hp,hpN,hc,hpos.symm,hends⟩

end OG.L4
