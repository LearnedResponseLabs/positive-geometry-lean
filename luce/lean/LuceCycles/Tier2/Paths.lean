-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier2.FiniteLaw
import LuceCycles.Tier2.Orbit

open Equiv Equiv.Perm Relation

namespace LuceCycles.Tier2

variable {n : ℕ} {G H : PartialGraph n} {π : Perm (Fin n)} {s t a b : Fin n}

/-- Inclusion of the directed edge relations. -/
def GraphExtends (G H : PartialGraph n) : Prop :=
  ∀ i j, G.edge i = some j → H.edge i = some j

theorem reaches_mono (h : GraphExtends G H) (hst : Reaches G s t) : Reaches H s t :=
  ReflTransGen.mono h _ _ hst

theorem edge_right_unique (G : PartialGraph n) : Relator.RightUnique (fun i j => G.edge i = some j) :=
  fun _ _ _ h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)

theorem edge_left_unique (hπ : π ∈ completions G) :
    Relator.LeftUnique (fun i j => G.edge i = some j) := by
  intro i i' j h h'
  exact π.injective ((hπ i j h).trans (hπ i' j h').symm)

theorem reaches_of_reverse (h : ReflTransGen (fun i j => G.edge j = some i) t s) :
    Reaches G s t := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head h

theorem reaches_compare_end (h₁ : Reaches G s a) (h₂ : Reaches G s b) :
    SameComponent G a b :=
  ReflTransGen.total_of_right_unique (edge_right_unique G) h₁ h₂

theorem freeLabel_reaches_eq (ha : FreeLabel G a) (h : Reaches G a b) : a = b := by
  rcases h.cases_head with heq | ⟨j, hj, _⟩
  · exact heq
  · rw [ha] at hj
    cases hj

theorem freeSlot_reaches_eq (hb : FreeSlot G b) (h : Reaches G a b) : a = b := by
  rcases h.cases_tail with heq | ⟨i, _, hi⟩
  · exact heq.symm
  · exact (hb i hi).elim

theorem reaches_sameCycle (hπ : π ∈ completions G) (hst : Reaches G s t) : π.SameCycle s t := by
  induction hst with
  | refl => exact .rfl
  | tail _ h ih => rw [← hπ _ _ h]; exact ih.apply_right

theorem exists_head (hπ : π ∈ completions G) (hs : ¬ ClosedComponent G s) :
    ∃ i, Reaches G s i ∧ FreeLabel G i := by
  classical
  by_contra! h
  have hedges (i : Fin n) (hi : Reaches G s i) : G.edge i = some (π i) := by
    cases he : G.edge i with
    | none => exact (h i hi he).elim
    | some j => rw [hπ i j he]
  have hpow (r : ℕ) : Reaches G s ((π ^ r) (π s)) := by
    induction r with
    | zero =>
      rw [pow_zero, one_apply]
      exact ReflTransGen.single (hedges s .refl)
    | succ r ih => rw [orbit_step]; exact ih.tail (hedges _ ih)
  have hchain (r : ℕ) : Reaches G (π s) ((π ^ r) (π s)) := by
    induction r with
    | zero => rw [pow_zero, one_apply]; exact .refl
    | succ r ih => rw [orbit_step]; exact ih.tail (hedges _ (hpow r))
  obtain ⟨r, hr⟩ := (SameCycle.refl π s).apply_left.exists_nat_pow_eq
  exact hs ⟨π s, hedges s .refl, Eq.subst (motive := fun z => Reaches G (π s) z) hr (hchain r)⟩

/-- Reverse the revealed edges, using a compatible permutation to name each possible owner. -/
def reverseGraph (G : PartialGraph n) (π : Perm (Fin n)) : PartialGraph n :=
  ⟨fun j => if G.edge (π.symm j) = some j then some (π.symm j) else none⟩

theorem reverse_edge (hπ : π ∈ completions G) :
    (reverseGraph G π).edge a = some b ↔ G.edge b = some a := by
  constructor
  · intro h
    simp only [reverseGraph] at h
    split at h
    · cases h
      assumption
    · cases h
  · intro h
    have he : π.symm a = b := (π.symm_apply_eq).2 ((hπ b a h).symm)
    simp [reverseGraph, he, h]

theorem exists_tail (hπ : π ∈ completions G) (hs : ¬ ClosedComponent G s) :
    ∃ j, Reaches G j s ∧ FreeSlot G j := by
  have hc : π.symm ∈ completions (reverseGraph G π) := by
    intro i j h
    exact π.symm_apply_eq.2 ((hπ _ _ ((reverse_edge hπ).1 h)).symm)
  have hopen : ¬ ClosedComponent (reverseGraph G π) s := by
    rintro ⟨i, hi, his⟩
    have hrs : Reaches G s i :=
      reaches_of_reverse (ReflTransGen.mono (fun _ _ h => (reverse_edge hπ).1 h) _ _ his)
    have he := (reverse_edge hπ).1 hi
    rcases hrs.cases_head with heq | ⟨j, hj, hji⟩
    · subst i
      exact hs ⟨s, he, .refl⟩
    · exact hs ⟨j, hj, hji.tail he⟩
  obtain ⟨j, hj, hfree⟩ := exists_head hc hopen
  refine ⟨j, reaches_of_reverse (ReflTransGen.mono (fun _ _ h => (reverse_edge hπ).1 h) _ _ hj), ?_⟩
  intro i hi
  have hji := (reverse_edge hπ).2 hi
  rw [hfree] at hji
  cases hji

theorem closed_of_reaches_closed (hπ : π ∈ completions G) (hst : Reaches G s t)
    (ht : ClosedComponent G t) : ClosedComponent G s := by
  by_contra hs
  obtain ⟨x, hx, hf⟩ := exists_head hπ hs
  rcases reaches_compare_end hst hx with htx | hxt
  · obtain ⟨u, hu, hut⟩ := ht
    have aux : ∀ y, Reaches G t y → Reaches G y t := by
      intro y hy
      induction hy with
      | refl => exact .refl
      | @tail v w htv hvw ih =>
        rcases ih.cases_head with he | ⟨z, hvz, hzt⟩
        · subst v
          have : u = w := edge_right_unique G hu hvw
          subst u
          exact hut
        · have : z = w := edge_right_unique G hvz hvw
          subst z
          exact hzt
    have he := freeLabel_reaches_eq hf (aux x htx)
    subst x
    rw [hf] at hu
    cases hu
  · have he := freeLabel_reaches_eq hf hxt
    subst x
    obtain ⟨u, hu, _⟩ := ht
    rw [hf] at hu
    cases hu

theorem extendGraph_edge {keep : Fin n → Fin n → Prop} :
    (extendGraph G π keep).edge a = some b ↔
      G.edge a = some b ∨ FreeLabel G a ∧ keep a (π a) ∧ π a = b := by
  classical
  cases h : G.edge a <;> simp [extendGraph, revealEdges, FreeLabel, h]

theorem extendGraph_extends (keep : Fin n → Fin n → Prop) :
    GraphExtends G (extendGraph G π keep) :=
  fun _ _ h => extendGraph_edge.2 (Or.inl h)

theorem extendGraph_completion (hπ : π ∈ completions G) (keep : Fin n → Fin n → Prop) :
    π ∈ completions (extendGraph G π keep) := by
  intro i j h
  rcases extendGraph_edge.1 h with h | ⟨_, _, h⟩
  · exact hπ i j h
  · exact h

end LuceCycles.Tier2
