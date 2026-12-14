/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourOrderIndex

noncomputable section
namespace Laminar

/-- A bounded simple walk from a degree-one vertex is determined in a graph of degree at most two. -/
lemma colour_walk_unique_from_endpoint {α : Type*} (R : α → α → Prop)
    (hRsym : Symmetric R)
    (hthree : ∀ a b c d, R a b → R a c → R a d → b ≠ c → b ≠ d → c ≠ d → False)
    {t : ℕ} (a b : ℕ → α)
    (ha : ∀ i j, i < t → j < t → a i = a j → i = j)
    (hb : ∀ i j, i < t → j < t → b i = b j → i = j)
    (hca : ∀ i, i + 1 < t → R (a i) (a (i + 1)))
    (hcb : ∀ i, i + 1 < t → R (b i) (b (i + 1)))
    (hend : ∀ x y, R (a 0) x → R (a 0) y → x = y)
    (hfirst : a 0 = b 0) : ∀ i, i < t → a i = b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    cases i with
    | zero => exact hfirst
    | succ i =>
      cases i with
      | zero =>
        apply hend
        · exact hca 0 hi
        · rw [hfirst]
          exact hcb 0 hi
      | succ j =>
        have hp : a j = b j := ih j (by omega) (by omega)
        have hc : a (j + 1) = b (j + 1) := ih (j + 1) (by omega) (by omega)
        by_contra hn
        apply hthree (a (j + 1)) (a j) (a (j + 2)) (b (j + 2))
        · exact hRsym (hca j (by omega))
        · exact hca (j + 1) hi
        · rw [hc]
          exact hcb (j + 1) hi
        · intro he
          have hh := ha j (j + 2) (by omega) hi he
          omega
        · intro he
          rw [hp] at he
          have hh := hb j (j + 2) (by omega) hi he
          omega
        · exact hn

/-- Two spanning simple walks of a path differ only by reversal. -/
theorem colour_walk_unique_or_reverse {α : Type*} (R : α → α → Prop)
    (hRsym : Symmetric R)
    (hthree : ∀ a b c d, R a b → R a c → R a d → b ≠ c → b ≠ d → c ≠ d → False)
    {t : ℕ} (ht : 0 < t) (a b : ℕ → α)
    (ha : ∀ i j, i < t → j < t → a i = a j → i = j)
    (hb : ∀ i j, i < t → j < t → b i = b j → i = j)
    (hca : ∀ i, i + 1 < t → R (a i) (a (i + 1)))
    (hcb : ∀ i, i + 1 < t → R (b i) (b (i + 1)))
    (hend : ∀ x y, R (a 0) x → R (a 0) y → x = y)
    (hcover : ∃ j < t, b j = a 0) :
    (∀ i, i < t → a i = b i) ∨ (∀ i, i < t → a i = b (t - 1 - i)) := by
  obtain ⟨j, hj, he⟩ := hcover
  have hedge : j = 0 ∨ j = t - 1 := by
    by_contra hh
    have hj0 : 0 < j := by omega
    have hj1 : j + 1 < t := by omega
    have hleft : R (a 0) (b (j - 1)) := by
      rw [← he]
      have h := hRsym (hcb (j - 1) (by omega))
      simpa only [Nat.sub_add_cancel hj0] using h
    have hright : R (a 0) (b (j + 1)) := by rw [← he]; exact hcb j hj1
    have hh := hb (j - 1) (j + 1) (by omega) hj1 (hend _ _ hleft hright)
    omega
  rcases hedge with rfl | hjlast
  · exact Or.inl (colour_walk_unique_from_endpoint R hRsym hthree a b ha hb hca hcb hend he.symm)
  · right
    apply colour_walk_unique_from_endpoint R hRsym hthree a (fun i => b (t - 1 - i)) ha
    · intro i j hi hj heq
      have hh := hb (t - 1 - i) (t - 1 - j) (by omega) (by omega) heq
      omega
    · exact hca
    · intro i hi
      have h := hRsym (hcb (t - 1 - (i + 1)) (by omega))
      have hh : t - 1 - (i + 1) + 1 = t - 1 - i := by omega
      simpa only [hh] using h
    · exact hend
    · simpa only [Nat.sub_zero, hjlast] using he.symm

end Laminar
