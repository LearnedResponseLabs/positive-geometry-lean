/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BookCond

/-! # Laminar, layer 6 (batch 4): `cor:books`, the two non-spine colourings -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

section colour

variable {X : Config n 3} {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}

lemma BookData.cA_a (a : Fin n) (y : ℕ → Fin n) (m : ℕ) : bookColouringA a y m a = true := by
  simp [bookColouringA]

lemma BookData.cB_a (a : Fin n) (y : ℕ → Fin n) (m : ℕ) : bookColouringB a y m a = true := by
  simp [bookColouringB]

lemma BookData.cA_b (hD : BookData X a b y m) : bookColouringA a y m b = false := by
  simp only [bookColouringA, decide_eq_false_iff_not, not_or, not_exists, not_and]
  refine ⟨hD.hab.symm, fun i hi _ h => (hD.ne i hi).2 h⟩

lemma BookData.cB_b (hD : BookData X a b y m) : bookColouringB a y m b = false := by
  simp only [bookColouringB, decide_eq_false_iff_not, not_or, not_exists, not_and]
  refine ⟨hD.hab.symm, fun i hi _ h => (hD.ne i hi).2 h⟩

lemma BookData.cA_page (hD : BookData X a b y m) {i : ℕ} (hi : i < m) :
    bookColouringA a y m (y i) = decide (Even i) := by
  unfold bookColouringA
  by_cases he : Even i
  · simp only [he, decide_true, decide_eq_true_eq]
    exact Or.inr ⟨i, hi, he, rfl⟩
  · simp only [he, decide_false, decide_eq_false_iff_not, not_or, not_exists, not_and]
    refine ⟨(hD.ne i hi).1, fun j hj hje hjy => he ?_⟩
    have := hD.inj j hj i hi hjy
    rw [← this]; exact hje

lemma BookData.cB_page (hD : BookData X a b y m) {i : ℕ} (hi : i < m) :
    bookColouringB a y m (y i) = decide (Odd i) := by
  unfold bookColouringB
  by_cases he : Odd i
  · simp only [he, decide_true, decide_eq_true_eq]
    exact Or.inr ⟨i, hi, he, rfl⟩
  · simp only [he, decide_false, decide_eq_false_iff_not, not_or, not_exists, not_and]
    refine ⟨(hD.ne i hi).1, fun j hj hje hjy => he ?_⟩
    have := hD.inj j hj i hi hjy
    rw [← this]; exact hje

lemma BookData.sgA (hD : BookData X a b y m) {q : ℕ} (hq : q < m) :
    cornerSg (bookColouringA a y m) b (y q) = 1 * (-1) ^ (q + 1) := by
  unfold cornerSg cornerSgn
  rw [hD.cA_page hq, hD.cA_b, negpow_eq]
  by_cases he : Even q
  · have h2 : (q + 1) % 2 ≠ 0 := by have := Nat.even_iff.mp he; omega
    simp [he, h2]
  · have h2 : (q + 1) % 2 = 0 := by
      have : q % 2 ≠ 0 := fun h => he (Nat.even_iff.mpr h)
      omega
    simp [he, h2]

lemma BookData.sgB (hD : BookData X a b y m) {q : ℕ} (hq : q < m) :
    cornerSg (bookColouringB a y m) b (y q) = -1 * (-1) ^ (q + 1) := by
  unfold cornerSg cornerSgn
  rw [hD.cB_page hq, hD.cB_b, negpow_eq]
  by_cases he : Odd q
  · have h2 : (q + 1) % 2 = 0 := by have := Nat.odd_iff.mp he; omega
    simp [he, h2]
  · have h2 : (q + 1) % 2 ≠ 0 := by
      have : q % 2 ≠ 1 := fun h => he (Nat.odd_iff.mpr h)
      omega
    simp [he, h2]

end colour

/-- **Books, the first non-spine colouring** (`cor:books`): the colouring with the paper's `y_1` on the side of `a`
is separable iff all `f_ijk` are positive at some point of the spine. -/
theorem book_separable_iff_pos (X : Config n 3) {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}
    (hX : Realizes X (bookTiles a b y m)) (hab : a ≠ b) (hm : 2 ≤ m) (hy : ∀ i < m, ∀ j < m, y i = y j → i = j)
    (hya : ∀ i < m, y i ≠ a ∧ y i ≠ b) :
    Separable X (bookColouringA a y m) ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple m i j k → 0 < bookF X a b y i j k t := by
  have hD : BookData X a b y m := ⟨hX, hab, hm, hy, hya⟩
  have hc : bookColouringA a y m a ≠ bookColouringA a y m b := by
    rw [BookData.cA_a, hD.cA_b]; simp
  rw [corner_separable_iff X hD.gp (bookColouringA a y m) hab hD.edge hc]
  constructor
  · rintro ⟨t, ht, hC⟩
    refine ⟨t, ht, fun i j k hT => ?_⟩
    have := (hD.book_cond_iff (bookColouringA a y m) (Or.inl rfl) hc (fun q hq => hD.sgA hq) ht).mp hC i j k hT
    simpa using this
  · rintro ⟨t, ht, H⟩
    exact ⟨t, ht, (hD.book_cond_iff (bookColouringA a y m) (Or.inl rfl) hc (fun q hq => hD.sgA hq) ht).mpr
      (fun i j k hT => by simpa using H i j k hT)⟩

/-- **Books, the second non-spine colouring** (`cor:books`): the colouring with `y_1` on the side of `b` is separable
iff all `f_ijk` are negative at some point of the spine. -/
theorem book_separable_iff_neg (X : Config n 3) {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}
    (hX : Realizes X (bookTiles a b y m)) (hab : a ≠ b) (hm : 2 ≤ m) (hy : ∀ i < m, ∀ j < m, y i = y j → i = j)
    (hya : ∀ i < m, y i ≠ a ∧ y i ≠ b) :
    Separable X (bookColouringB a y m) ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple m i j k → bookF X a b y i j k t < 0 := by
  have hD : BookData X a b y m := ⟨hX, hab, hm, hy, hya⟩
  have hc : bookColouringB a y m a ≠ bookColouringB a y m b := by
    rw [BookData.cB_a, hD.cB_b]; simp
  rw [corner_separable_iff X hD.gp (bookColouringB a y m) hab hD.edge hc]
  constructor
  · rintro ⟨t, ht, hC⟩
    refine ⟨t, ht, fun i j k hT => ?_⟩
    have := (hD.book_cond_iff (bookColouringB a y m) (Or.inr rfl) hc (fun q hq => hD.sgB hq) ht).mp hC i j k hT
    linarith
  · rintro ⟨t, ht, H⟩
    exact ⟨t, ht, (hD.book_cond_iff (bookColouringB a y m) (Or.inr rfl) hc (fun q hq => hD.sgB hq) ht).mpr
      (fun i j k hT => by have := H i j k hT; linarith)⟩

end Laminar
