/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PosSecFill
import Laminar.StackFacesGraph

noncomputable section
namespace Laminar

/-- Every neighbour of one of the six stacked labels is an old bipyramid label. -/
lemma posSec_fill11_neighbor (u v : Fin 11) (hu : 5 ≤ u.val)
    (h : u ≠ v ∧ ∃ T ∈ fill11, u ∈ T ∧ v ∈ T) : v.val < 5 := by
  obtain ⟨hne, T, hT, huT, hvT⟩ := h
  simp only [fill11, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at huT hvT hne
    norm_num at huT hvT
    omega


theorem fill11_no_hamiltonian (X : Config 11 3) (hX : Realizes X fill11) (a : Fin 11)
    (p : (hullGraph X).Walk a a) : ¬ p.IsHamiltonianCycle := by
  classical
  intro hp
  have hlen : p.length = 11 := hp.length_eq
  have hinj : Function.Injective (fun i : Fin 11 => p.getVert i.val) := by
    intro i j hij
    apply Fin.ext
    exact hp.isCycle.getVert_injOn' (by change i.val ≤ p.length - 1; omega)
      (by change j.val ≤ p.length - 1; omega) hij
  let e : Fin 11 ≃ Fin 11 := Equiv.ofBijective (fun i : Fin 11 => p.getVert i.val)
    ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hadj (i : Fin 11) : (hullGraph X).Adj (e i) (e (finRotate 11 i)) := by
    change (hullGraph X).Adj (p.getVert i.val) (p.getVert (finRotate 11 i).val)
    have hi : i.val < p.length := by omega
    have he := p.adj_getVert_succ hi
    by_cases hil : i = Fin.last 10
    · subst i
      have hend : p.getVert 11 = a := by simpa only [hlen] using p.getVert_length
      simpa only [Fin.val_last, finRotate_last, Fin.val_zero, hend, p.getVert_zero] using he
    · rw [coe_finRotate_of_ne_last hil]
      exact he
  let next : Fin 11 ≃ Fin 11 := e.symm.trans ((finRotate 11).trans e)
  have hnext (u : Fin 11) : (hullGraph X).Adj u (next u) := by
    simpa [next] using hadj (e.symm u)
  let f : Fin 6 → Fin 5 := fun i =>
    ⟨(next ⟨i.val + 5, by omega⟩).val,
      posSec_fill11_neighbor _ _ (by simp)
        ((stacking_graph X (by omega) hX.1 hX.2 _ _).mp (hnext _))⟩
  have hf : Function.Injective f := by
    intro i j hij
    have heq : next (⟨i.val + 5, by omega⟩ : Fin 11) =
        next (⟨j.val + 5, by omega⟩ : Fin 11) := by
      apply Fin.ext
      exact congrArg (fun z : Fin 5 => z.val) hij
    have heq := congrArg Fin.val (next.injective heq)
    apply Fin.ext
    simpa using heq
  have hc := Fintype.card_le_of_injective f hf
  norm_num at hc

end Laminar
