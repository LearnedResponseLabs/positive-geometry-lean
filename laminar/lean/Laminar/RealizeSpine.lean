/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeDefs
import Laminar.SectionStack
import Laminar.ColourBasic

noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

lemma realize_separable_not {X : Config n k} {c : Fin n → Bool} (hs : Separable X c) :
    Separable X (fun i => !c i) := by
  obtain ⟨g, hg⟩ := (separable_iff_strictlySeparates X c).mp hs
  apply (separable_iff_strictlySeparates X _).mpr
  refine ⟨-g, ?_⟩
  intro i
  constructor
  · intro hi
    have hci : c i = false := by simpa using hi
    exact neg_pos.mpr ((hg i).2 hci)
  · intro hi
    have hci : c i = true := by simpa using hi
    exact neg_neg_of_pos ((hg i).1 hci)

lemma realize_spineColouring_separable {K : Finset (Finset (Fin n))} {c : Fin n → Bool}
    (hc : SpineColouring K c) (X : Config n 3) (hX : Realizes X K) : Separable X c := by
  obtain ⟨a, b, hab, hc⟩ := hc
  have hs := spine_separable X hX.1 hX.2 hab
  cases hca : c a
  · have he : c = fun i => !decide (i = a ∨ i = b) := by
      funext i
      have hh := hc i
      rw [hca] at hh
      cases hci : c i <;> simp only [hci] at hh ⊢ <;> simp_all only [Bool.false_eq_true, Bool.true_eq_false,
        iff_false, iff_true, false_iff, true_iff, decide_true, decide_false, Bool.not_true, Bool.not_false]
    rw [he]
    exact realize_separable_not hs
  · have he : c = fun i => decide (i = a ∨ i = b) := by
      funext i
      have hh := hc i
      rw [hca] at hh
      cases hci : c i <;> simp only [hci] at hh ⊢ <;> simp_all only [Bool.false_eq_true, Bool.true_eq_false,
        iff_false, iff_true, false_iff, true_iff, decide_true, decide_false, Bool.not_true, Bool.not_false]
    rwa [he]

/-- The reverse implication of the frozen LTC-22 statement. -/
lemma realize_spineColouring_forall {K : Finset (Finset (Fin n))} {c : Fin n → Bool}
    (hc : SpineColouring K c) : ∀ X : Config n 3, Realizes X K → Separable X c :=
  realize_spineColouring_separable hc

/-- The forward implication of the frozen LTC-23 statement. -/
lemma realize_blocking_implies_no_spine {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K)
    (h : ∃ X : Config n 3, Realizes X K ∧ ∀ c : Fin n → Bool, Balanced K c → ¬ Separable X c) :
    ¬ ∃ a b : Fin n, IsSpine K a b := by
  obtain ⟨X, hX, hb⟩ := h
  rintro ⟨a, b, hab⟩
  exact hb (fun i => decide (i = a ∨ i = b)) (spine_balanced hK hab)
    (spine_separable X hX.1 hX.2 hab)

end Laminar
