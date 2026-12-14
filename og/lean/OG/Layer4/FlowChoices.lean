/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.Flow
set_option backward.isDefEq.respectTransparency false
open BigOperators
open scoped symmDiff
noncomputable section
namespace OG.L4

def EdgeMove {N : ℕ} (gs : List (Fin (2*N))) (e : ℕ) : Prop :=
  (gs[e]?).map (fun g => (g.val % 2 = 1 : Bool)) = some true

instance {N : ℕ} (gs : List (Fin (2*N))) (e : ℕ) : Decidable (EdgeMove gs e) := by
  unfold EdgeMove; infer_instance

def edgeMoves {N E : ℕ} (gs : List (Fin (2*N))) (F : Finset (Fin E)) : Finset (Fin E) :=
  F.filter fun e => EdgeMove gs e.val

def SpikeForced {N E : ℕ} (gs : List (Fin (2*N))) (F : Finset (Fin E)) : Prop :=
  ∀ q : Fin E, ∀ k, spikeLabel gs q.val = some k →
    (q ∈ F ↔ k ∈ labelsOdd gs ((edgeMoves gs F).filter fun e => e < q))

lemma edgePair_append_left {N : ℕ} (gs : List (Fin (2*N))) (g : Fin (2*N)) (e : ℕ) (he : e < gs.length) :
    edgePair (gs++[g]) e = edgePair gs e := by
  unfold edgePair; rw [List.getElem?_append_left he]

lemma spikeLabel_append_left {N : ℕ} (gs : List (Fin (2*N))) (g : Fin (2*N)) (e : ℕ) (he : e < gs.length) :
    spikeLabel (gs++[g]) e = spikeLabel gs e := by
  unfold spikeLabel; rw [List.getElem?_append_left he]

lemma edgeMove_append_left {N : ℕ} (gs : List (Fin (2*N))) (g : Fin (2*N)) (e : ℕ) (he : e < gs.length) :
    EdgeMove (gs++[g]) e ↔ EdgeMove gs e := by
  unfold EdgeMove; rw [List.getElem?_append_left he]

lemma edgeMove_at {N : ℕ} (gs : List (Fin (2*N))) (g : Fin (2*N)) (e : ℕ)
    (he : gs[e]? = some g) : EdgeMove gs e ↔ g.val%2=1 := by
  simp [EdgeMove,he]

lemma edgePair_not_edge {N : ℕ} (gs : List (Fin (2*N))) (e : ℕ) (he : ¬ EdgeMove gs e) :
    edgePair gs e = ∅ := by
  unfold edgePair
  cases h : gs[e]? with
  | none => rfl
  | some g => have hn : g.val%2 ≠ 1 := by simpa [EdgeMove,h] using he
              simp [hn]

lemma labelsOdd_empty {N E : ℕ} (gs : List (Fin (2*N))) : labelsOdd gs (∅ : Finset (Fin E)) = ∅ := by
  simp [labelsOdd]

lemma labelsOdd_insert {N E : ℕ} (gs : List (Fin (2*N))) (T : Finset (Fin E)) (q : Fin E) (hq : q ∉ T) :
    labelsOdd gs (insert q T) = labelsOdd gs T ∆ edgePair gs q.val := by
  ext k
  simp only [labelsOdd,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_symmDiff]
  by_cases hk : k ∈ edgePair gs q.val
  · have hqf : q ∉ T.filter (fun e => k ∈ edgePair gs e.val) := by simp [hq]
    simp only [Finset.filter_insert,if_pos hk,Finset.card_insert_of_notMem hqf,parity_toggle,hk,↓reduceIte]
    tauto
  · simp [Finset.filter_insert,hk]

lemma labelsOdd_append_old {N E : ℕ} (gs : List (Fin (2*N))) (g : Fin (2*N))
    (T : Finset (Fin E)) (hT : ∀ e ∈ T, e.val < gs.length) :
    labelsOdd (gs++[g]) T = labelsOdd gs T := by
  unfold labelsOdd
  congr 1
  funext k
  congr 2
  congr 1
  apply Finset.filter_congr
  intro e he
  rw [edgePair_append_left gs g e.val (hT e he)]

lemma edgeMoves_erase_append {N E : ℕ} (gs : List (Fin (2*N))) (g : Fin (2*N))
    (F : Finset (Fin E)) (q : Fin E) (hq : q.val = gs.length)
    (hF : ∀ e ∈ F, e.val ≤ gs.length) :
    edgeMoves (gs++[g]) (F.erase q) = edgeMoves gs (F.erase q) := by
  apply Finset.filter_congr
  intro e he
  have he' := Finset.mem_erase.mp he
  have heq : e.val ≠ q.val := fun h => he'.1 (Fin.ext h)
  apply edgeMove_append_left
  have := hF e he'.2
  omega

lemma edgeMoves_append {N E : ℕ} (gs : List (Fin (2*N))) (g : Fin (2*N))
    (F : Finset (Fin E)) (q : Fin E) (hq : q.val = gs.length)
    (hF : ∀ e ∈ F, e.val ≤ gs.length) :
    edgeMoves (gs++[g]) F =
      if q ∈ F ∧ g.val%2=1 then insert q (edgeMoves gs (F.erase q)) else edgeMoves gs (F.erase q) := by
  have hget : (gs++[g])[q.val]? = some g := by simp [hq]
  ext e
  by_cases heq : e = q
  · subst e
    simp only [edgeMoves,Finset.mem_filter,edgeMove_at _ _ _ hget]
    split_ifs <;> simp_all
  · have hm : e ∈ F → e.val < gs.length := by
      intro he
      have := hF e he
      have hn : e.val ≠ q.val := fun h => heq (Fin.ext h)
      omega
    by_cases heF : e ∈ F
    · have heM := edgeMove_append_left gs g e.val (hm heF)
      simp only [edgeMoves,Finset.mem_filter,Finset.mem_erase,heq,not_false_eq_true,true_and,heF,heM]
      split_ifs <;> simp [heq,heF]
    · simp only [edgeMoves,Finset.mem_filter,heF,false_and,Finset.mem_erase,and_false]
      split_ifs <;> simp [heq,heF]

lemma labelsOdd_edgeMoves_append {N E : ℕ} (gs : List (Fin (2*N))) (g : Fin (2*N))
    (F : Finset (Fin E)) (q : Fin E) (hq : q.val = gs.length)
    (hF : ∀ e ∈ F, e.val ≤ gs.length) :
    labelsOdd (gs++[g]) (edgeMoves (gs++[g]) F) =
      if q ∈ F ∧ g.val%2=1 then
        labelsOdd gs (edgeMoves gs (F.erase q)) ∆ edgePair (gs++[g]) q.val
      else labelsOdd gs (edgeMoves gs (F.erase q)) := by
  have hT : ∀ e ∈ edgeMoves gs (F.erase q), e.val < gs.length := by
    intro e he
    have he' := Finset.mem_erase.mp (Finset.mem_filter.mp he).1
    have hn : e.val ≠ q.val := fun h => he'.1 (Fin.ext h)
    have := hF e he'.2
    omega
  rw [edgeMoves_append gs g F q hq hF]
  split_ifs
  · rw [labelsOdd_insert _ _ q (by simp [edgeMoves]),labelsOdd_append_old gs g _ hT]
  · rw [labelsOdd_append_old gs g _ hT]

lemma prefix_edgeMoves_append {N E : ℕ} (gs : List (Fin (2*N))) (g : Fin (2*N))
    (F : Finset (Fin E)) (q : Fin E) (hq : q.val = gs.length) (r : Fin E) (hr : r.val ≤ gs.length) :
    ((edgeMoves (gs++[g]) F).filter fun e => e < r) =
      ((edgeMoves gs (F.erase q)).filter fun e => e < r) := by
  ext e
  by_cases her : e < r
  · have he : e.val < gs.length := by have := e.isLt; change e.val < r.val at her; omega
    have heq : e ≠ q := by intro eq; have := congrArg Fin.val eq; omega
    simp [edgeMoves,her,heq,edgeMove_append_left gs g e.val he]
  · simp [her]

lemma labelsOdd_prefix_append {N E : ℕ} (gs : List (Fin (2*N))) (g : Fin (2*N))
    (F : Finset (Fin E)) (q : Fin E) (hq : q.val = gs.length) (r : Fin E) (hr : r.val ≤ gs.length) :
    labelsOdd (gs++[g]) ((edgeMoves (gs++[g]) F).filter fun e => e < r) =
      labelsOdd gs ((edgeMoves gs (F.erase q)).filter fun e => e < r) := by
  rw [prefix_edgeMoves_append gs g F q hq r hr]
  apply labelsOdd_append_old
  intro e he
  have her : e.val < r.val := (Finset.mem_filter.mp he).2
  omega

lemma SpikeForced_append {N E : ℕ} (gs : List (Fin (2*N))) (g : Fin (2*N))
    (F : Finset (Fin E)) (q : Fin E) (hq : q.val = gs.length)
    (hF : ∀ e ∈ F, e.val ≤ gs.length) :
    SpikeForced (gs++[g]) F ↔ SpikeForced gs (F.erase q) ∧
      (∀ k, spikeLabel (gs++[g]) q.val = some k →
        (q ∈ F ↔ k ∈ labelsOdd gs (edgeMoves gs (F.erase q)))) := by
  have hT : ((edgeMoves gs (F.erase q)).filter fun e => e < q) = edgeMoves gs (F.erase q) := by
    apply Finset.filter_eq_self.mpr
    intro e he
    have he' := Finset.mem_erase.mp (Finset.mem_filter.mp he).1
    have hn : e.val ≠ q.val := fun h => he'.1 (Fin.ext h)
    have := hF e he'.2
    change e.val < q.val
    omega
  have bounds (xs : List (Fin (2*N))) (r : Fin E) (k : Fin N) (hs : spikeLabel xs r.val = some k) : r.val < xs.length := by
    by_contra hn
    unfold spikeLabel at hs
    rw [List.getElem?_eq_none (by omega)] at hs
    contradiction
  unfold SpikeForced
  constructor
  · intro h
    constructor
    · intro r k hs
      have hr := bounds gs r k hs
      have hs' : spikeLabel (gs++[g]) r.val = some k := by rw [spikeLabel_append_left gs g r.val hr]; exact hs
      have hh := h r k hs'
      rw [labelsOdd_prefix_append gs g F q hq r hr.le] at hh
      have hn : r ≠ q := by intro eq; have := congrArg Fin.val eq; omega
      exact ⟨fun hrF => hh.mp (Finset.mem_erase.mp hrF).2,
        fun hk => Finset.mem_erase.mpr ⟨hn,hh.mpr hk⟩⟩
    · intro k hs
      have hh := h q k hs
      rw [labelsOdd_prefix_append gs g F q hq q (by omega),hT] at hh
      exact hh
  · rintro ⟨h,hlast⟩ r k hs
    by_cases heq : r = q
    · subst r
      rw [labelsOdd_prefix_append gs g F q hq q (by omega),hT]
      exact hlast k hs
    · have hr : r.val < gs.length := by
        have hrr : r.val < (gs++[g]).length := bounds (gs++[g]) r k hs
        have hn : r.val ≠ q.val := fun h => heq (Fin.ext h)
        simp only [List.length_append,List.length_singleton] at hrr
        omega
      rw [spikeLabel_append_left gs g r.val hr] at hs
      have hh := h r k hs
      rw [labelsOdd_prefix_append gs g F q hq r hr.le]
      exact ⟨fun hrF => hh.mp (Finset.mem_erase.mpr ⟨heq,hrF⟩),
        fun hk => (Finset.mem_erase.mp (hh.mpr hk)).2⟩

end OG.L4
