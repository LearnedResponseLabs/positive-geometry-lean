/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskCycleBase
import Laminar.ColourMixed

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma TetStack.disk_cycleData {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {c : Fin n → Bool} (hc : Balanced K c) : DiskCycleData K c := by
  classical
  revert hc
  induction h with
  | @tile T hT =>
    intro hc
    have ht : (T.filter fun a => c a = true).card = 2 := hc T (by simp)
    have hf := hc.filter_card (TetStack.tile hT) false (Finset.mem_singleton_self T)
    obtain ⟨a,b,hab,hpos⟩ := Finset.card_eq_two.mp ht
    obtain ⟨d,e,hde,hneg⟩ := Finset.card_eq_two.mp hf
    have ha : c a = true := by
      have hm : a ∈ T.filter (fun x => c x = true) := hpos.symm ▸ (show a ∈ ({a,b} : Finset (Fin n)) by simp)
      exact (Finset.mem_filter.mp hm).2
    have hb : c b = true := by
      have hm : b ∈ T.filter (fun x => c x = true) := hpos.symm ▸ (show b ∈ ({a,b} : Finset (Fin n)) by simp)
      exact (Finset.mem_filter.mp hm).2
    have hd : c d = false := by
      have hm : d ∈ T.filter (fun x => c x = false) := hneg.symm ▸ (show d ∈ ({d,e} : Finset (Fin n)) by simp)
      exact (Finset.mem_filter.mp hm).2
    have he : c e = false := by
      have hm : e ∈ T.filter (fun x => c x = false) := hneg.symm ▸ (show e ∈ ({d,e} : Finset (Fin n)) by simp)
      exact (Finset.mem_filter.mp hm).2
    have hpart : T.filter (fun a => c a = true) ∪ T.filter (fun a => c a = false) = T := by
      ext x; cases hcx : c x <;> simp [hcx]
    rw [hpos,hneg] at hpart
    have heq : T = {a,b,d,e} := by rw [← hpart]; ext x; simp [or_comm,or_left_comm,or_assoc]
    rw [heq]
    exact disk_cycle_base_explicit hab hde ha hb hd he
  | @stack S F K p h hp hF hu ih =>
    intro hc
    exact disk_cycle_step h hp hF hu hc (ih (fun T hT => hc T (Finset.mem_insert_of_mem hT)))

theorem boundary_cycle {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) {c : Fin n → Bool}
    (hc : Balanced K c) :
    ∃ e : Fin (2 * n - 4) → Finset (Fin n), Function.Injective e ∧ (∀ i, e i ∈ mixedEdges K c) ∧
      (∀ x ∈ mixedEdges K c, ∃ i, e i = x) ∧ (∀ i, e i ∪ e (finRotate _ i) ∈ boundaryFaces K) ∧
      ∀ F ∈ boundaryFaces K, ∃! i, e i ∪ e (finRotate _ i) = F := by
  classical
  obtain ⟨f,hcy,_,hbij⟩ := h.disk_cycleData hc
  let s := (mixedEdges K c).toFinset
  have hsc : s.card = 2 * n - 4 := by
    exact (Set.ncard_eq_toFinset_card' (mixedEdges K c)).symm.trans (mixed_edge_ncard h hc)
  have hn : 4 ≤ n := by simpa using h.card_lower
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hcy' : f.IsCycleOn s := by simpa only [s,Set.coe_toFinset] using hcy
  obtain ⟨e,he,hm,hsurj,hnext⟩ := disk_cycle_listing hcy' ha
  rw [← hsc]
  have hem : ∀ i, e i ∈ mixedEdges K c := fun i => by simpa only [s,Set.mem_toFinset] using hm i
  refine ⟨e,he,hem,?_,?_,?_⟩
  · intro x hx
    exact hsurj x (by simpa only [s,Set.mem_toFinset] using hx)
  · intro i
    rw [hnext]
    exact hbij.mapsTo (hem i)
  · intro F hF
    obtain ⟨x,hxm,hxF⟩ := hbij.surjOn hF
    obtain ⟨i,hi⟩ := hsurj x (by simpa only [s,Set.mem_toFinset] using hxm)
    refine ⟨i,?_,?_⟩
    · change e i ∪ e (finRotate _ i) = F
      rw [hnext,hi]
      exact hxF
    · intro j hj
      apply he
      apply hbij.injOn (hem j) (hem i)
      change e j ∪ f (e j) = e i ∪ f (e i)
      change e j ∪ e (finRotate _ j) = F at hj
      rw [hnext] at hj
      rw [hi,hj]
      exact hxF.symm

end Laminar
