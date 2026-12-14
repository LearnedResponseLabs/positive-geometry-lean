/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.Build
import Mathlib.Data.Finset.SymmDiff
set_option backward.isDefEq.respectTransparency false
open BigOperators
open scoped symmDiff
namespace OG.L4

lemma step_ends_length {N : ℕ} (s : BuildState N) (g : Fin (2*N)) :
    (stepState s g).ends.length = s.ends.length+1 := by
  unfold stepState; split_ifs <;> simp

lemma fold_ends_length {N : ℕ} (gs : List (Fin (2*N))) (s : BuildState N) :
    (gs.foldl stepState s).ends.length = s.ends.length+gs.length := by
  induction gs generalizing s with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih, step_ends_length]; simp [Nat.add_assoc,Nat.add_comm]

lemma build_edgeCount (N : ℕ) (gs : List (Fin (2*N))) : (buildGraph N gs).edgeCount = gs.length := by
  exact (fold_ends_length gs (startState N)).trans (by simp [startState])

/-- Degree before reduction to the finite vertex type. -/
def rawDegree {E : ℕ} (es : List (ℕ × ℕ)) (F : Finset (Fin E)) (v : ℕ) : ℕ :=
  ∑ e ∈ F, ((if (es.getD e.val (0,0)).1 = v then 1 else 0) +
    (if (es.getD e.val (0,0)).2 = v then 1 else 0))

/-- The parity constraint on the current boundary, with the ambient move type kept fixed. -/
def BoundaryParity {N E : ℕ} (es : List (ℕ × ℕ)) (bd : Fin N → ℕ)
    (F : Finset (Fin E)) (S : Finset (Fin N)) : Prop :=
  ∀ v, rawDegree es F v % 2 = 1 ↔ v ∈ S.image bd

lemma rawDegree_append {E : ℕ} (es : List (ℕ × ℕ)) (xy : ℕ × ℕ)
    (F : Finset (Fin E)) (q : Fin E) (hq : q.val = es.length)
    (hF : ∀ e ∈ F, e.val ≤ es.length) (v : ℕ) :
    rawDegree (es++[xy]) F v = rawDegree es (F.erase q) v +
      if q ∈ F then ((if xy.1 = v then 1 else 0)+(if xy.2 = v then 1 else 0)) else 0 := by
  have old : rawDegree (es++[xy]) (F.erase q) v = rawDegree es (F.erase q) v := by
    apply Finset.sum_congr rfl
    intro e he
    have he' := Finset.mem_erase.mp he
    have hv : e.val < es.length := by
      have := hF e he'.2
      have hn : e.val ≠ q.val := fun h => he'.1 (Fin.ext h)
      omega
    rw [List.getD_append _ _ _ _ hv]
  have last : (es++[xy]).getD q.val (0,0) = xy := by
    rw [hq,List.getD_append_right _ _ _ _ (le_refl _)]
    simp
  by_cases hqF : q ∈ F
  · unfold rawDegree at old ⊢
    rw [← Finset.sum_erase_add F _ hqF, old, last, if_pos hqF]
  · simpa only [if_neg hqF,add_zero,Finset.erase_eq_of_notMem hqF] using old

lemma rawDegree_zero {E : ℕ} (es : List (ℕ × ℕ)) (F : Finset (Fin E)) (v : ℕ)
    (hF : ∀ e ∈ F, e.val < es.length)
    (hne : ∀ xy ∈ es, xy.1 ≠ v ∧ xy.2 ≠ v) : rawDegree es F v = 0 := by
  apply Finset.sum_eq_zero
  intro e he
  have hm : es.getD e.val (0,0) ∈ es := by
    rw [List.getD_eq_getElem _ _ (hF e he)]
    exact List.getElem_mem _
  have hn := hne _ hm
  simp only [if_neg hn.1, if_neg hn.2, add_zero]

lemma boundary_image_mem {N : ℕ} (bd : Fin N → ℕ) (hi : Function.Injective bd)
    (S : Finset (Fin N)) (k : Fin N) : bd k ∈ S.image bd ↔ k ∈ S := by
  constructor
  · rintro hx; obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hx; exact hi he ▸ ha
  · intro hk; exact Finset.mem_image.mpr ⟨k,hk,rfl⟩

lemma update_boundary_image {N : ℕ} (bd : Fin N → ℕ) (hi : Function.Injective bd)
    (V : ℕ) (hf : ∀ k, bd k ≠ V) (S : Finset (Fin N)) (k : Fin N) (v : ℕ) :
    v ∈ S.image (Function.update bd k V) ↔
      if v = V then k ∈ S else if v = bd k then False else v ∈ S.image bd := by
  simp only [Finset.mem_image]
  by_cases hv : v = V
  · subst v
    simp only [↓reduceIte]
    constructor
    · rintro ⟨a,ha,he⟩
      by_cases hak : a = k
      · simpa only [hak] using ha
      · rw [Function.update_of_ne hak] at he
        exact False.elim (hf a he)
    · intro hk; exact ⟨k,hk,Function.update_self _ _ _⟩
  · rw [if_neg hv]
    by_cases ha : v = bd k
    · subst v
      simp only [↓reduceIte, iff_false, not_exists, not_and]
      intro a ha he
      by_cases hak : a = k
      · subst a; rw [Function.update_self] at he; exact hv he.symm
      · rw [Function.update_of_ne hak] at he
        exact hak (hi he)
    · rw [if_neg ha]
      constructor
      · rintro ⟨a,haS,he⟩
        have hak : a ≠ k := by intro heq; subst a; rw [Function.update_self] at he; exact hv he.symm
        rw [Function.update_of_ne hak] at he
        exact ⟨a,haS,he⟩
      · rintro ⟨a,haS,he⟩
        have hak : a ≠ k := by intro heq; subst a; exact ha he.symm
        exact ⟨a,haS,by rw [Function.update_of_ne hak]; exact he⟩

lemma parity_toggle (d : ℕ) : (d+1)%2=1 ↔ ¬ d%2=1 := by omega

lemma edge_boundary_parity {N E : ℕ} (es : List (ℕ × ℕ)) (bd : Fin N → ℕ)
    (hi : Function.Injective bd) (a b : Fin N) (hab : a ≠ b) (F : Finset (Fin E))
    (q : Fin E) (hq : q.val = es.length) (hF : ∀ e ∈ F, e.val ≤ es.length) (S : Finset (Fin N)) :
    BoundaryParity (es++[(bd a,bd b)]) bd F S ↔
      BoundaryParity es bd (F.erase q) (if q ∈ F then S ∆ {a,b} else S) := by
  unfold BoundaryParity
  simp_rw [rawDegree_append es (bd a,bd b) F q hq hF]
  by_cases hqF : q ∈ F
  · simp only [if_pos hqF,Finset.image_symmDiff _ _ hi,Finset.image_insert,Finset.image_singleton]
    apply forall_congr'
    intro v
    have hn : bd a ≠ bd b := fun he => hab (hi he)
    simp only [Finset.mem_symmDiff,Finset.mem_insert,Finset.mem_singleton]
    by_cases ha : bd a = v <;> by_cases hb : bd b = v <;>
      simp only [ha,hb,↓reduceIte,add_zero,zero_add,parity_toggle] <;> first | exact False.elim (hn (ha.trans hb.symm)) | tauto
  · simp only [if_neg hqF,add_zero]

lemma spike_boundary_parity {N E : ℕ} (es : List (ℕ × ℕ)) (bd : Fin N → ℕ)
    (hi : Function.Injective bd) (V : ℕ) (hf : ∀ k, bd k ≠ V)
    (hne : ∀ xy ∈ es, xy.1 ≠ V ∧ xy.2 ≠ V)
    (k : Fin N) (F : Finset (Fin E)) (q : Fin E) (hq : q.val = es.length)
    (hF : ∀ e ∈ F, e.val ≤ es.length) (S : Finset (Fin N)) :
    BoundaryParity (es++[(bd k,V)]) (Function.update bd k V) F S ↔
      BoundaryParity es bd (F.erase q) S ∧ (q ∈ F ↔ k ∈ S) := by
  have hFp : ∀ e ∈ F.erase q, e.val < es.length := by
    intro e he
    have he' := Finset.mem_erase.mp he
    have := hF e he'.2
    have hn : e.val ≠ q.val := fun h => he'.1 (Fin.ext h)
    omega
  have hz := rawDegree_zero es (F.erase q) V hFp hne
  have hvS : V ∉ S.image bd := by
    intro he; obtain ⟨a,ha,he⟩ := Finset.mem_image.mp he; exact hf a he
  have hkS := boundary_image_mem bd hi S k
  have hkv : bd k ≠ V := hf k
  unfold BoundaryParity
  simp_rw [rawDegree_append es (bd k,V) F q hq hF, update_boundary_image bd hi V hf S k]
  constructor
  · intro h
    have hV := h V
    have hk := h (bd k)
    have hqS : q ∈ F ↔ k ∈ S := by
      rw [hz] at hV
      by_cases hqF : q ∈ F <;> simpa [hkv,hqF] using hV
    refine ⟨?_,hqS⟩
    intro v
    by_cases hv : v = V
    · subst v; simp [hz,hvS]
    · by_cases ha : v = bd k
      · subst v
        simp only [if_neg hkv.symm,if_true,if_neg hkv,add_zero] at hk
        rw [hkS]
        by_cases hqF : q ∈ F <;> simp only [hqF,↓reduceIte,add_zero,parity_toggle,iff_false,not_not] at hk hqS <;> tauto
      · have hh := h v
        simpa only [if_neg hv,if_neg ha,if_neg (Ne.symm ha),if_neg (Ne.symm hv),add_zero,ite_self] using hh
  · rintro ⟨h,hqS⟩ v
    have hv := h v
    by_cases hvV : v = V
    · subst v
      simp only [hz,if_true,if_neg hkv,zero_add,add_zero]
      by_cases hqF : q ∈ F <;> simp_all
    · by_cases hvk : v = bd k
      · subst v
        rw [hkS] at hv
        simp only [if_neg hvV,if_true,if_neg (Ne.symm hvV),add_zero]
        by_cases hqF : q ∈ F <;> simp only [hqF,↓reduceIte,add_zero,parity_toggle,iff_false] at hqS ⊢ <;> tauto
      · simpa only [if_neg hvV,if_neg hvk,if_neg (Ne.symm hvk),if_neg (Ne.symm hvV),add_zero,ite_self] using hv

end OG.L4
