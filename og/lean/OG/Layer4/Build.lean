/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4Defs
import Mathlib.Tactic
import Mathlib.Data.List.GetD
set_option backward.isDefEq.respectTransparency false

namespace OG.L4

structure StateOK {N : ℕ} (s : BuildState N) : Prop where
  bd_lt : ∀ a, s.bd a < s.vertexCount
  bd_inj : Function.Injective s.bd
  ends_lt : ∀ xy ∈ s.ends, xy.1 < s.vertexCount ∧ xy.2 < s.vertexCount
  consecutive : ∀ xy ∈ s.ends, ∀ a b,
    xy.1 = s.bd a → xy.2 = s.bd b →
    b.val = (a.val+1) % N ∨ a.val = (b.val+1) % N

lemma start_ok (N : ℕ) : StateOK (startState N) := by
  constructor
  · exact fun a => a.isLt
  · exact fun a b h => Fin.ext h
  · simp [startState]
  · simp [startState]

lemma step_ok {N : ℕ} (s : BuildState N) (h : StateOK s) (g : Fin (2*N)) : StateOK (stepState s g) := by
  by_cases hg : g.val % 2 = 0
  · let k : Fin N := ⟨g.val / 2, by have := g.isLt; omega⟩
    simp only [stepState, if_pos hg]
    change StateOK
      { vertexCount := s.vertexCount+1
        bd := Function.update s.bd k s.vertexCount
        ends := s.ends ++ [(s.bd k, s.vertexCount)] }
    constructor
    · intro a
      by_cases ha : a = k
      · subst a; simp
      · simp only [Function.update_of_ne ha]; exact (h.bd_lt a).trans (Nat.lt_succ_self _)
    · intro a b hab
      by_cases ha : a = k
      · subst a
        by_cases hb : b = k
        · exact hb.symm
        · simp only [Function.update_self, Function.update_of_ne hb] at hab
          have := h.bd_lt b; omega
      · by_cases hb : b = k
        · subst b
          simp only [Function.update_self, Function.update_of_ne ha] at hab
          have := h.bd_lt a; omega
        · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
          exact h.bd_inj hab
    · intro xy hxy
      rcases List.mem_append.mp hxy with hxy | hxy
      · have ht := h.ends_lt xy hxy; exact ⟨Nat.lt_succ_of_lt ht.1, Nat.lt_succ_of_lt ht.2⟩
      · have he : xy = (s.bd k, s.vertexCount) := List.mem_singleton.mp hxy
        subst xy
        exact ⟨Nat.lt_succ_of_lt (h.bd_lt k), Nat.lt_succ_self _⟩
    · intro xy hxy a b ha hb
      rcases List.mem_append.mp hxy with hxy | hxy
      · have ht := h.ends_lt xy hxy
        have hak : a ≠ k := by intro he; subst a; simp only [Function.update_self] at ha; omega
        have hbk : b ≠ k := by intro he; subst b; simp only [Function.update_self] at hb; omega
        simp only [Function.update_of_ne hak, Function.update_of_ne hbk] at ha hb
        exact h.consecutive xy hxy a b ha hb
      · have he : xy = (s.bd k, s.vertexCount) := List.mem_singleton.mp hxy
        subst xy
        dsimp only at ha hb
        have hak : a ≠ k := by
          intro he; subst a; simp only [Function.update_self] at ha
          have := h.bd_lt k; omega
        rw [Function.update_of_ne hak] at ha
        exact False.elim (hak (h.bd_inj ha).symm)
  · let a : Fin N := ⟨(g.val-1)/2, by have := g.isLt; omega⟩
    let b : Fin N := ⟨((g.val+1)/2) % N, Nat.mod_lt _ (by have := g.isLt; omega)⟩
    simp only [stepState, if_neg hg]
    change StateOK { s with ends := s.ends ++ [(s.bd a, s.bd b)] }
    constructor
    · exact h.bd_lt
    · exact h.bd_inj
    · intro xy hxy
      rcases List.mem_append.mp hxy with hxy | hxy
      · exact h.ends_lt xy hxy
      · have he : xy = (s.bd a, s.bd b) := List.mem_singleton.mp hxy
        subst xy
        exact ⟨h.bd_lt a, h.bd_lt b⟩
    · intro xy hxy x y hx hy
      rcases List.mem_append.mp hxy with hxy | hxy
      · exact h.consecutive xy hxy x y hx hy
      · have he : xy = (s.bd a, s.bd b) := List.mem_singleton.mp hxy
        subst xy
        have hax : a = x := h.bd_inj hx
        have hby : b = y := h.bd_inj hy
        subst x; subst y
        apply Or.inl
        dsimp only [a,b]
        congr 1
        omega

lemma fold_ok {N : ℕ} (gs : List (Fin (2*N))) (s : BuildState N) (h : StateOK s) :
    StateOK (gs.foldl stepState s) := by
  induction gs generalizing s with
  | nil => exact h
  | cons g gs ih => exact ih (stepState s g) (step_ok s h g)

lemma build_ok (N : ℕ) (gs : List (Fin (2*N))) : StateOK (buildState N gs) :=
  fold_ok gs (startState N) (start_ok N)

lemma build_consecutive_candidate {N : ℕ} (gs : List (Fin (2*N)))
    (e : Fin (buildGraph N gs).edgeCount) (a b : Fin N)
    (ha : ((buildGraph N gs).ends e).1 = (buildGraph N gs).boundary a)
    (hb : ((buildGraph N gs).ends e).2 = (buildGraph N gs).boundary b) :
    b.val = (a.val+1) % N ∨ a.val = (b.val+1) % N := by
  let s := buildState N gs
  have hs := build_ok N gs
  have he : e.val < s.ends.length := e.isLt
  have hmem : s.ends.getD e.val (0,0) ∈ s.ends := by
    rw [List.getD_eq_getElem _ _ he]
    exact List.getElem_mem he
  have hxy := hs.ends_lt _ hmem
  have ha' := congrArg Fin.val ha
  have hb' := congrArg Fin.val hb
  change (s.ends.getD e.val (0,0)).1 % max s.vertexCount 1 = s.bd a % max s.vertexCount 1 at ha'
  change (s.ends.getD e.val (0,0)).2 % max s.vertexCount 1 = s.bd b % max s.vertexCount 1 at hb'
  have hv : s.vertexCount ≤ max s.vertexCount 1 := le_max_left _ _
  rw [Nat.mod_eq_of_lt (hxy.1.trans_le hv), Nat.mod_eq_of_lt ((hs.bd_lt a).trans_le hv)] at ha'
  rw [Nat.mod_eq_of_lt (hxy.2.trans_le hv), Nat.mod_eq_of_lt ((hs.bd_lt b).trans_le hv)] at hb'
  exact hs.consecutive _ hmem a b ha' hb'

end OG.L4
