/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.FlowChoices
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
open scoped symmDiff
namespace OG.L4

lemma buildState_append {N : ℕ} (gs : List (Fin (2*N))) (g : Fin (2*N)) :
    buildState N (gs++[g]) = stepState (buildState N gs) g := by
  simp [buildState,List.foldl_append]

lemma symmDiff_eq_switch {α : Type*} [DecidableEq α] (A B K : Finset α) :
    A = B ∆ K ↔ A ∆ K = B := by
  constructor
  · intro h; ext k; have he := Finset.ext_iff.mp h k
    simp only [Finset.mem_symmDiff] at he ⊢
    tauto
  · intro h; ext k; have he := Finset.ext_iff.mp h k
    simp only [Finset.mem_symmDiff] at he ⊢
    tauto

lemma edge_labels_distinct {N : ℕ} (hN : 2 ≤ N) (g : Fin (2*N)) (hg : g.val%2=1) :
    (g.val-1)/2 ≠ ((g.val+1)/2)%N := by
  have hgv := g.isLt
  intro he
  by_cases hb : (g.val+1)/2 < N
  · rw [Nat.mod_eq_of_lt hb] at he; omega
  · have hq : (g.val+1)/2=N := by omega
    rw [hq,Nat.mod_self] at he; omega

lemma flow_choices {N E : ℕ} (hN : 2 ≤ N) (gs : List (Fin (2*N))) :
    ∀ (F : Finset (Fin E)) (S : Finset (Fin N)), gs.length ≤ E →
      (∀ e ∈ F, e.val < gs.length) →
      (BoundaryParity (buildState N gs).ends (buildState N gs).bd F S ↔
        labelsOdd gs (edgeMoves gs F) = S ∧ SpikeForced gs F) := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro F S hgs hF
    have hFe : F = ∅ := by
      ext e
      simp only [Finset.notMem_empty,iff_false]
      intro he; have := hF e he; simp at this
    subst F
    have hforced : SpikeForced ([] : List (Fin (2*N))) (∅ : Finset (Fin E)) := by
      intro q k hs; simp [spikeLabel] at hs
    simp only [edgeMoves,Finset.filter_empty,labelsOdd_empty,hforced,and_true]
    constructor
    · intro hp
      apply Finset.ext
      intro k
      have hh := hp k.val
      change (0%2=1 ↔ k.val ∈ S.image Fin.val) at hh
      have hn : k ∉ S := by
        intro hk
        have hi : k.val ∈ S.image Fin.val := Finset.mem_image.mpr ⟨k,hk,rfl⟩
        have hf := hh.mpr hi
        omega
      simp [hn]
    · intro he
      subst S
      intro v
      simp [buildState,startState,rawDegree]
  | @append_singleton gs g ih =>
    intro F S hgs hF
    let s := buildState N gs
    have hs : StateOK s := build_ok N gs
    have hlen : s.ends.length = gs.length := by
      simpa [s,buildState,startState] using fold_ends_length gs (startState N)
    let q : Fin E := ⟨gs.length,by simp only [List.length_append,List.length_singleton] at hgs; omega⟩
    have hq : q.val = s.ends.length := hlen.symm
    have hqg : q.val = gs.length := rfl
    have hF' : ∀ e ∈ F, e.val ≤ s.ends.length := by
      intro e he; have := hF e he; simp only [List.length_append,List.length_singleton] at this; omega
    have hFp : ∀ e ∈ F.erase q, e.val < gs.length := by
      intro e he
      have he' := Finset.mem_erase.mp he
      have := hF' e he'.2
      have hn : e.val ≠ q.val := fun h => he'.1 (Fin.ext h)
      omega
    have hget : (gs++[g])[q.val]? = some g := by simp [hqg]
    have hchoices := labelsOdd_edgeMoves_append gs g F q hqg (by intro e he; rw [← hlen]; exact hF' e he)
    have hforced := SpikeForced_append gs g F q hqg (by intro e he; rw [← hlen]; exact hF' e he)
    have hgs' : gs.length ≤ E := by simp only [List.length_append,List.length_singleton] at hgs; omega
    rw [buildState_append]
    by_cases hg : g.val%2=0
    · let k : Fin N := ⟨g.val/2,by have := g.isLt; omega⟩
      have hb : ∀ k, s.bd k ≠ s.vertexCount := by intro k he; have := hs.bd_lt k; omega
      have he : ∀ xy ∈ s.ends, xy.1 ≠ s.vertexCount ∧ xy.2 ≠ s.vertexCount := by
        intro xy hxy; have := hs.ends_lt xy hxy; constructor <;> omega
      change BoundaryParity (stepState s g).ends (stepState s g).bd F S ↔ _
      simp only [stepState,if_pos hg]
      rw [spike_boundary_parity s.ends s.bd hs.bd_inj s.vertexCount hb he k F q hq hF' S]
      rw [ih (F.erase q) S hgs' hFp]
      rw [hchoices,hforced]
      have hg1 : ¬g.val%2=1 := by omega
      simp only [hg1,and_false,↓reduceIte]
      have hsp : spikeLabel (gs++[g]) q.val = some k := by simp [spikeLabel,hget,hg,k]
      rw [hsp]
      simp only [Option.some.injEq,forall_eq]
      constructor
      · rintro ⟨⟨hl,hf⟩,hqS⟩
        refine ⟨hl,hf,?_⟩
        intro k' he
        subst k'
        simpa only [hl] using hqS
      · rintro ⟨hl,hf,hqS⟩; exact ⟨⟨hl,hf⟩,by simpa only [hl] using hqS k rfl⟩
    · have hg1 : g.val%2=1 := by omega
      let a : Fin N := ⟨(g.val-1)/2,by have := g.isLt; omega⟩
      let b : Fin N := ⟨((g.val+1)/2)%N,Nat.mod_lt _ (by omega)⟩
      have hab : a ≠ b := by intro he; exact edge_labels_distinct hN g hg1 (congrArg Fin.val he)
      change BoundaryParity (stepState s g).ends (stepState s g).bd F S ↔ _
      simp only [stepState,if_neg hg]
      rw [edge_boundary_parity s.ends s.bd hs.bd_inj a b hab F q hq hF' S]
      rw [ih (F.erase q) _ hgs' hFp,hchoices,hforced]
      have hsp : spikeLabel (gs++[g]) q.val = none := by simp [spikeLabel,hget,hg]
      have hep : edgePair (gs++[g]) q.val = {a,b} := by simp [edgePair,hget,hg1,a,b]
      rw [hsp,hep]
      simp only [reduceCtorEq,false_implies,forall_const,and_true,hg1]
      by_cases hqF : q ∈ F
      · simp only [if_pos hqF]
        rw [symmDiff_eq_switch]
        simp
      · simp [hqF]

end OG.L4
