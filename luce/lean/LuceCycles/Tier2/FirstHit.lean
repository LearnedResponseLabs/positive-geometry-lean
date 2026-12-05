-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier2.Paths

open Equiv Equiv.Perm Relation

namespace LuceCycles.Tier2

/-- A positive-length walk whose first arrival in the stop set is in the goal set. -/
def hitsWithin {n : ℕ} (G : PartialGraph n) (stop goal : Finset (Fin n)) :
    ℕ → Fin n → Prop
  | 0, _ => False
  | r + 1, x => ∃ y, G.edge x = some y ∧
      (y ∈ goal ∨ y ∉ stop ∧ hitsWithin G stop goal r y)

variable {n : ℕ} {G : PartialGraph n} {stop goal : Finset (Fin n)} {x y a : Fin n}

theorem hitsWithin_mono {r r' : ℕ} (hle : r ≤ r')
    (h : hitsWithin G stop goal r x) : hitsWithin G stop goal r' x := by
  induction r' generalizing r x with
  | zero =>
    have : r = 0 := by omega
    subst r
    exact h
  | succ r' ih =>
    cases r with
    | zero => exact h.elim
    | succ r =>
      obtain ⟨y, hy, hyhit | ⟨hyout, hmore⟩⟩ := h
      · exact ⟨y, hy, Or.inl hyhit⟩
      · exact ⟨y, hy, Or.inr ⟨hyout, ih (by omega) hmore⟩⟩

theorem hitsWithin_reaches {r : ℕ} (h : hitsWithin G stop goal r x) :
    ∃ z ∈ goal, Reaches G x z := by
  induction r generalizing x with
  | zero => exact h.elim
  | succ r ih =>
    obtain ⟨y, hy, hyhit | ⟨_, hmore⟩⟩ := h
    · exact ⟨y, hyhit, .single hy⟩
    · obtain ⟨z, hz, hyz⟩ := ih hmore
      exact ⟨z, hz, hyz.head hy⟩

theorem hits_of_edge_reaches (he : G.edge x = some y) (hyr : Reaches G y a)
    (ha : a ∈ goal) (hstop : ∀ u b, b ∈ stop → G.edge u = some b → Reaches G b a → b = a) :
    ∃ r, hitsWithin G stop goal r x := by
  induction hyr using ReflTransGen.head_induction_on generalizing x with
  | refl => exact ⟨1, a, he, Or.inl ha⟩
  | @head y z hyz hza ih =>
    classical
    by_cases hmem : y ∈ stop
    · have : y = a := hstop x y hmem he (hza.head hyz)
      subst y
      exact ⟨1, a, he, Or.inl ha⟩
    · obtain ⟨r, hr⟩ := ih hyz
      exact ⟨r + 1, y, he, Or.inr ⟨hmem, hr⟩⟩

theorem hits_either_of_edge_reaches (he : G.edge x = some y) (hyr : Reaches G y a)
    (ha : a ∈ stop) :
    ∃ r, hitsWithin G stop stop r x := by
  induction hyr using ReflTransGen.head_induction_on generalizing x with
  | refl => exact ⟨1, a, he, Or.inl ha⟩
  | @head y z hyz _ ih =>
    classical
    by_cases hmem : y ∈ stop
    · exact ⟨1, y, he, Or.inl hmem⟩
    · obtain ⟨r, hr⟩ := ih hyz
      exact ⟨r + 1, y, he, Or.inr ⟨hmem, hr⟩⟩

theorem hitsWithin_union {A B : Finset (Fin n)} {r : ℕ} :
    hitsWithin G stop (A ∪ B) r x ↔ hitsWithin G stop A r x ∨ hitsWithin G stop B r x := by
  classical
  induction r generalizing x with
  | zero => simp [hitsWithin]
  | succ r ih =>
    simp only [hitsWithin, Finset.mem_union, ih]
    aesop

theorem exists_uniform_hit_bound {α : Type*} [Fintype α] (F : α → PartialGraph n)
    (stop goal : Finset (Fin n)) (x : Fin n) :
    ∃ r, ∀ z, (∃ l, hitsWithin (F z) stop goal l x) ↔ hitsWithin (F z) stop goal r x := by
  classical
  let steps (z : α) := if h : ∃ l, hitsWithin (F z) stop goal l x then Nat.find h else 0
  refine ⟨Finset.univ.sup steps, fun z => ⟨?_, fun h => ⟨_, h⟩⟩⟩
  intro h
  have hh : hitsWithin (F z) stop goal (steps z) x := by
    simp only [steps, dif_pos h]
    exact Nat.find_spec h
  exact hitsWithin_mono (Finset.le_sup (Finset.mem_univ z)) hh

end LuceCycles.Tier2
