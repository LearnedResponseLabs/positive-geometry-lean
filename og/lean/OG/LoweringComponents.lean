/- SPDX-License-Identifier: Apache-2.0 -/
import OG.AdjacentCrossing
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem crossingStep_symm {N : ℕ} (t : Matching N) {a b : Fin (2*N)}
    (h : CrossingStep t a b) : CrossingStep t b a := by
  rcases h with h | h
  · exact Or.inl (by rw [← h,t.involutive])
  · exact Or.inr (by simpa only [crosses,raw_cross_symm] using h)

theorem crossingReach_symm {N : ℕ} (t : Matching N) {a b : Fin (2*N)}
    (h : CrossingReach t a b) : CrossingReach t b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact Relation.ReflTransGen.head (crossingStep_symm t h) ih

theorem component_eq_of_reach {N : ℕ} (t : Matching N) {a b : Fin (2*N)}
    (h : CrossingReach t a b) : component t a = component t b := by
  classical
  ext v
  simp only [component,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ha => (crossingReach_symm t h).trans ha, fun hb => h.trans hb⟩

theorem components_of_two {N : ℕ} (t : Matching N) (p q : Fin (2*N))
    (h : ∀ v, CrossingReach t p v ∨ CrossingReach t q v) :
    (componentCount t = 1 ∨ componentCount t = 2) ∧
      (componentCount t = 2 → ¬ CrossingReach t p q) := by
  classical
  have himg : Finset.univ.image (component t) = {component t p,component t q} := by
    ext C
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨v,rfl⟩
      rcases h v with hv | hv
      · exact Or.inl (component_eq_of_reach t hv).symm
      · exact Or.inr (component_eq_of_reach t hv).symm
    · rintro (rfl | rfl)
      · exact ⟨p,rfl⟩
      · exact ⟨q,rfl⟩
  have hcount : componentCount t = ({component t p,component t q} : Finset _).card := congrArg Finset.card himg
  constructor
  · by_cases he : component t p = component t q
    · exact Or.inl (by simpa [he] using hcount)
    · exact Or.inr (by simpa [he] using hcount)
  · intro hc hr
    have he := component_eq_of_reach t hr
    simp [he] at hcount
    omega

/-- Exchanging two adjacent endpoints changes connectivity only between their two chords. -/
theorem exchange_reach_two {N : ℕ} (t : Matching N) (i : Fin (2*N))
    (hc : CrossingConnected t) (hp : t.partner i ≠ next i) :
    ∀ v, CrossingReach (exchange t i) i v ∨ CrossingReach (exchange t i) (next i) v := by
  let F : Finset (Fin (2*N)) := {i,next i,t.partner i,t.partner (next i)}
  let P := fun v => CrossingReach (exchange t i) i v ∨ CrossingReach (exchange t i) (next i) v
  have he1 := exchange_self t i hp
  have he2 := exchange_next t i hp
  have hmark (v) (hv : v ∈ F) : P v := by
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with hv | hv | hv | hv
    · rw [hv]; exact Or.inl Relation.ReflTransGen.refl
    · rw [hv]; exact Or.inr Relation.ReflTransGen.refl
    · rw [hv]; exact Or.inr (Relation.ReflTransGen.single (Or.inl he2))
    · rw [hv]; exact Or.inl (Relation.ReflTransGen.single (Or.inl he1))
  have houtside (v) (hv : v ∉ F) :
      v ≠ i ∧ v ≠ next i ∧ t.partner v ≠ i ∧ t.partner v ≠ next i ∧
        (exchange t i).partner v = t.partner v := by
    have hn : v ≠ i ∧ v ≠ next i ∧ v ≠ t.partner i ∧ v ≠ t.partner (next i) := by
      simpa only [F,Finset.mem_insert,Finset.mem_singleton,not_or] using hv
    have ha : t.partner v ≠ i := by
      intro h; exact hn.2.2.1 (by simpa only [t.involutive v] using congrArg t.partner h)
    have hb : t.partner v ≠ next i := by
      intro h; exact hn.2.2.2 (by simpa only [t.involutive v] using congrArg t.partner h)
    exact ⟨hn.1,hn.2.1,ha,hb,exchange_other t i v hn.1 hn.2.1 ha hb⟩
  have hcross1 (v) (hv : v ∉ F) (h : crosses i (t.partner i) v (t.partner v)) : P v := by
    have ho := houtside v hv
    have he := adjacent_spectator i (t.partner i) v (t.partner v) ⟨ho.1,ho.2.1⟩ ⟨ho.2.2.1,ho.2.2.2.1⟩
    have h1 : crossWeight (i.val,(t.partner i).val) (v.val,(t.partner v).val) = 1 := if_pos h
    rw [h1] at he
    have hx : crosses (next i) (t.partner i) v (t.partner v) := by
      simpa only [crossWeight,ite_eq_left_iff,zero_ne_one,imp_false,not_not,crosses] using he.symm
    apply Or.inr
    apply Relation.ReflTransGen.single
    apply Or.inr
    rwa [he2,ho.2.2.2.2]
  have hcross2 (v) (hv : v ∉ F) (h : crosses (next i) (t.partner (next i)) v (t.partner v)) : P v := by
    have ho := houtside v hv
    have he := adjacent_spectator i (t.partner (next i)) v (t.partner v) ⟨ho.1,ho.2.1⟩ ⟨ho.2.2.1,ho.2.2.2.1⟩
    have h1 : crossWeight ((next i).val,(t.partner (next i)).val) (v.val,(t.partner v).val) = 1 := if_pos h
    rw [h1] at he
    have hx : crosses i (t.partner (next i)) v (t.partner v) := by
      simpa only [crossWeight,ite_eq_left_iff,zero_ne_one,imp_false,not_not,crosses] using he
    apply Or.inl
    apply Relation.ReflTransGen.single
    apply Or.inr
    rwa [he1,ho.2.2.2.2]
  have hprop {a b} (ha : P a) (hab : CrossingStep t a b) : P b := by
    by_cases hbF : b ∈ F
    · exact hmark b hbF
    by_cases haF : a ∈ F
    · rcases hab with hab | hab
      · have hb : t.partner b = a := by rw [← hab,t.involutive]
        have hF : t.partner a ∈ F := by
          simp only [F,Finset.mem_insert,Finset.mem_singleton] at haF
          rcases haF with h | h | h | h <;> rw [h] <;> simp [F,t.involutive i,t.involutive (next i)]
        exact False.elim (hbF (hab ▸ hF))
      · simp only [F,Finset.mem_insert,Finset.mem_singleton] at haF
        rcases haF with h | h | h | h
        · rw [h] at hab; exact hcross1 b hbF hab
        · rw [h] at hab; exact hcross2 b hbF hab
        · rw [h,t.involutive,crosses_swap_left] at hab; exact hcross1 b hbF hab
        · rw [h,t.involutive,crosses_swap_left] at hab; exact hcross2 b hbF hab
    · have hoa := (houtside a haF).2.2.2.2
      have hob := (houtside b hbF).2.2.2.2
      have hs : CrossingStep (exchange t i) a b := by
        simpa only [CrossingStep,hoa,hob] using hab
      rcases ha with ha | ha
      · exact Or.inl (ha.tail hs)
      · exact Or.inr (ha.tail hs)
  intro v
  have hr := hc i v
  induction hr with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | tail _ hab ih => exact hprop ih hab

end OG.L1
namespace OG
open L1

theorem lowering_components {N : ℕ} (t : Matching N) (i : Fin (2*N))
    (hc : CrossingConnected t) (hi : stateB t i) :
    (componentCount (exchange t i) = 1 ∨ componentCount (exchange t i) = 2) ∧
    (componentCount (exchange t i) = 2 → ¬ CrossingReach (exchange t i) i (next i)) := by
  have hp : t.partner i ≠ next i := by
    intro he
    have ho := (stateB_iff_order t i).mp hi
    rw [he] at ho
    unfold before at ho
    omega
  exact components_of_two (exchange t i) i (next i) (exchange_reach_two t i hc hp)

end OG
#print axioms OG.lowering_components
