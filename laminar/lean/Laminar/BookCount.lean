/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BookColour
import Laminar.ColourCounting
import Laminar.ColourBridge
import Laminar.SectionStack

/-! # Laminar, layer 6 (batch 4): `cor:books`, the number of sections of a book

The six balanced colourings of a book are the spine colouring, the two non-spine colourings `A`, `B`, and their exchanges;
the spine colouring is separable, and so is its exchange. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

lemma card_filter_four {p q r s : Fin n} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ s) (h4 : q ≠ r) (h5 : q ≠ s)
    (h6 : r ≠ s) (f : Fin n → Bool) :
    (({p, q, r, s} : Finset (Fin n)).filter fun x => f x = true).card =
      (if f p = true then 1 else 0) + (if f q = true then 1 else 0) + (if f r = true then 1 else 0) +
        (if f s = true then 1 else 0) := by
  classical
  rw [Finset.card_filter, Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]),
    Finset.sum_insert (by simp [h6]), Finset.sum_singleton]
  ring

lemma separable_not {X : Config n 3} {c : Fin n → Bool} (h : Separable X c) : Separable X fun x => !c x := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨-a, -b, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · have hc : c i = false := by simpa using hi
    have := (hab i).2 hc
    simp only [neg_dotProduct]; linarith
  · have hc : c i = true := by simpa using hi
    have := (hab i).1 hc
    simp only [neg_dotProduct]; linarith

lemma separable_not_iff {X : Config n 3} {c : Fin n → Bool} : Separable X (fun x => !c x) ↔ Separable X c := by
  constructor
  · intro h
    have := separable_not h
    simpa using this
  · exact separable_not

/-- The six balanced colourings of a book. -/
def bookSix (a b : Fin n) (y : ℕ → Fin n) (m : ℕ) : Fin 6 → (Fin n → Bool) :=
  ![fun x => decide (x = a ∨ x = b), fun x => !decide (x = a ∨ x = b), bookColouringA a y m,
    fun x => !bookColouringA a y m x, bookColouringB a y m, fun x => !bookColouringB a y m x]

/-- The values of a colouring at `a`, `b`, `y 0`, `y 1`. -/
def bookPat (a b : Fin n) (y : ℕ → Fin n) (c : Fin n → Bool) : Bool × Bool × Bool × Bool :=
  (c a, c b, c (y 0), c (y 1))

section six

variable {X : Config n 3} {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}

lemma BookData.pat_six (hD : BookData X a b y m) (i : Fin 6) :
    bookPat a b y (bookSix a b y m i) =
      ![(true, true, false, false), (false, false, true, true), (true, false, true, false),
        (false, true, false, true), (true, false, false, true), (false, true, true, false)] i := by
  have hm := hD.hm
  have h0 := hD.ne 0 (by omega)
  have h1 := hD.ne 1 (by omega)
  fin_cases i
  · simp [bookPat, bookSix, h0.1, h0.2, h1.1, h1.2, hD.hab]
  · simp [bookPat, bookSix, h0.1, h0.2, h1.1, h1.2, hD.hab]
  · simp [bookPat, bookSix, hD.cA_b, hD.cA_page (i := 0) (by omega), hD.cA_page (i := 1) (by omega),
      BookData.cA_a]
  · simp [bookPat, bookSix, hD.cA_b, hD.cA_page (i := 0) (by omega), hD.cA_page (i := 1) (by omega),
      BookData.cA_a]
  · simp [bookPat, bookSix, hD.cB_b, hD.cB_page (i := 0) (by omega), hD.cB_page (i := 1) (by omega),
      BookData.cB_a]
  · simp [bookPat, bookSix, hD.cB_b, hD.cB_page (i := 0) (by omega), hD.cB_page (i := 1) (by omega),
      BookData.cB_a]

lemma BookData.six_inj (hD : BookData X a b y m) : Function.Injective (bookSix a b y m) := by
  intro i j hij
  have h := congrArg (bookPat a b y) hij
  rw [hD.pat_six i, hD.pat_six j] at h
  fin_cases i <;> fin_cases j <;> simp_all

lemma BookData.tile_four (hD : BookData X a b y m) {i : ℕ} (hi : i + 1 < m) :
    ({a, b, y i, y (i + 1)} : Finset (Fin n)).card = 4 := by
  have hm := hD.hm
  have h0 := hD.ne i (by omega)
  have h1 := hD.ne (i + 1) hi
  exact card4_of_ne hD.hab h0.1.symm h1.1.symm h0.2.symm h1.2.symm
    (hD.y_ne_y (i := i) (j := i + 1) (by omega) hi (by omega))

lemma BookData.balanced_not (hD : BookData X a b y m) {c : Fin n → Bool} (hb : Balanced (bookTiles a b y m) c) :
    Balanced (bookTiles a b y m) fun x => !c x := by
  classical
  intro T hT
  have hm := hD.hm
  obtain ⟨i, hi, rfl⟩ := (mem_bookTiles (by omega)).mp hT
  have h := Finset.card_filter_add_card_filter_not (s := ({a, b, y i, y (i + 1)} : Finset (Fin n)))
    (fun x => c x = true)
  have h4 := hD.tile_four hi
  have h2 := hb _ hT
  have e : (({a, b, y i, y (i + 1)} : Finset (Fin n)).filter fun x => ¬ c x = true) =
      ({a, b, y i, y (i + 1)} : Finset (Fin n)).filter fun x => (!c x) = true := by
    apply Finset.filter_congr
    intro x _
    cases c x <;> simp
  rw [e] at h
  show (({a, b, y i, y (i + 1)} : Finset (Fin n)).filter fun x => (!c x) = true).card = 2
  omega

lemma BookData.balanced_spine (hD : BookData X a b y m) :
    Balanced (bookTiles a b y m) fun x => decide (x = a ∨ x = b) := by
  classical
  intro T hT
  have hm := hD.hm
  obtain ⟨i, hi, rfl⟩ := (mem_bookTiles (by omega)).mp hT
  have h0 := hD.ne i (by omega)
  have h1 := hD.ne (i + 1) hi
  rw [card_filter_four hD.hab h0.1.symm h1.1.symm h0.2.symm h1.2.symm
    (hD.y_ne_y (i := i) (j := i + 1) (by omega) hi (by omega))]
  simp [h0.1, h0.2, h1.1, h1.2]

lemma BookData.balanced_A (hD : BookData X a b y m) : Balanced (bookTiles a b y m) (bookColouringA a y m) := by
  classical
  intro T hT
  have hm := hD.hm
  obtain ⟨i, hi, rfl⟩ := (mem_bookTiles (by omega)).mp hT
  have h0 := hD.ne i (by omega)
  have h1 := hD.ne (i + 1) hi
  rw [card_filter_four hD.hab h0.1.symm h1.1.symm h0.2.symm h1.2.symm
    (hD.y_ne_y (i := i) (j := i + 1) (by omega) hi (by omega))]
  rw [BookData.cA_a, hD.cA_b, hD.cA_page (by omega), hD.cA_page hi]
  by_cases he : Even i
  · have : ¬ Even (i + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
    simp [he, this]
  · have : Even (i + 1) := by rw [Nat.even_add_one]; exact he
    simp [he, this]

lemma BookData.balanced_B (hD : BookData X a b y m) : Balanced (bookTiles a b y m) (bookColouringB a y m) := by
  classical
  intro T hT
  have hm := hD.hm
  obtain ⟨i, hi, rfl⟩ := (mem_bookTiles (by omega)).mp hT
  have h0 := hD.ne i (by omega)
  have h1 := hD.ne (i + 1) hi
  rw [card_filter_four hD.hab h0.1.symm h1.1.symm h0.2.symm h1.2.symm
    (hD.y_ne_y (i := i) (j := i + 1) (by omega) hi (by omega))]
  rw [BookData.cB_a, hD.cB_b, hD.cB_page (by omega), hD.cB_page hi]
  by_cases he : Odd i
  · have : ¬ Odd (i + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr he
    simp [he, this]
  · have : Odd (i + 1) := by rw [Nat.odd_add_one]; exact he
    simp [he, this]

lemma BookData.six_balanced (hD : BookData X a b y m) (i : Fin 6) :
    Balanced (bookTiles a b y m) (bookSix a b y m i) := by
  fin_cases i
  · exact hD.balanced_spine
  · exact hD.balanced_not hD.balanced_spine
  · exact hD.balanced_A
  · exact hD.balanced_not hD.balanced_A
  · exact hD.balanced_B
  · exact hD.balanced_not hD.balanced_B

end six

open Classical in
/-- **The sections of a book** (`cor:books`): the separable balanced colourings number
`2 (1 + [∃ t : f > 0] + [∃ t : f < 0])`, each counted with its exchange. -/
theorem book_sections_ncard (X : Config n 3) {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}
    (hX : Realizes X (bookTiles a b y m)) (hab : a ≠ b) (hm : 2 ≤ m) (hy : ∀ i < m, ∀ j < m, y i = y j → i = j)
    (hya : ∀ i < m, y i ≠ a ∧ y i ≠ b) :
    {c : Fin n → Bool | Balanced (bookTiles a b y m) c ∧ Separable X c}.ncard =
      2 * (1 + (if ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple m i j k → 0 < bookF X a b y i j k t then 1 else 0)
        + (if ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple m i j k → bookF X a b y i j k t < 0 then 1 else 0)) := by
  have hD : BookData X a b y m := ⟨hX, hab, hm, hy, hya⟩
  set K := bookTiles a b y m with hK
  -- the six balanced colourings
  have hbal : {c : Fin n → Bool | Balanced K c} = Set.range (bookSix a b y m) := by
    symm
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · rintro _ ⟨i, rfl⟩; exact hD.six_balanced i
    · rw [balanced_ncard (tetStack_of_stacking X hD.gp hD.stack), Set.ncard_range_of_injective hD.six_inj]
      simp
  have hsepA := book_separable_iff_pos X hX hab hm hy hya
  have hsepB := book_separable_iff_neg X hX hab hm hy hya
  have hS : Separable X (fun x => decide (x = a ∨ x = b)) := by
    have := spine_separable X hD.gp hD.stack (a := a) (b := b)
      ⟨hab, fun T hT => by
        obtain ⟨i, hi, rfl⟩ := (mem_bookTiles (by omega)).mp hT
        simp⟩
    exact this
  have hset : {c : Fin n → Bool | Balanced K c ∧ Separable X c} =
      ↑((Finset.univ.filter fun i : Fin 6 => Separable X (bookSix a b y m i)).image (bookSix a b y m)) := by
    ext c
    simp only [Set.mem_setOf_eq, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨hb, hs⟩
      have : c ∈ {c : Fin n → Bool | Balanced K c} := hb
      rw [hbal] at this
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, hs, rfl⟩
    · rintro ⟨i, hs, rfl⟩
      exact ⟨hD.six_balanced i, hs⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hD.six_inj, Finset.card_filter,
    Fin.sum_univ_six]
  have e0 : Separable X (bookSix a b y m 0) := hS
  have e1 : Separable X (bookSix a b y m 1) := separable_not hS
  have e2 : Separable X (bookSix a b y m 2) ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple m i j k → 0 < bookF X a b y i j k t := hsepA
  have e3 : Separable X (bookSix a b y m 3) ↔ Separable X (bookSix a b y m 2) := separable_not_iff
  have e4 : Separable X (bookSix a b y m 4) ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple m i j k → bookF X a b y i j k t < 0 := hsepB
  have e5 : Separable X (bookSix a b y m 5) ↔ Separable X (bookSix a b y m 4) := separable_not_iff
  simp only [if_pos e0, if_pos e1]
  by_cases hA : Separable X (bookSix a b y m 2) <;> by_cases hB : Separable X (bookSix a b y m 4)
  · have hA' := e2.mp hA
    have hB' := e4.mp hB
    rw [if_pos hA, if_pos (e3.mpr hA), if_pos hB, if_pos (e5.mpr hB), if_pos hA', if_pos hB']
  · have hA' := e2.mp hA
    have hB' : ¬ ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple m i j k → bookF X a b y i j k t < 0 := fun h => hB (e4.mpr h)
    rw [if_pos hA, if_pos (e3.mpr hA), if_neg hB, if_neg (fun h => hB (e5.mp h)), if_pos hA', if_neg hB']
  · have hA' : ¬ ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple m i j k → 0 < bookF X a b y i j k t := fun h => hA (e2.mpr h)
    have hB' := e4.mp hB
    rw [if_neg hA, if_neg (fun h => hA (e3.mp h)), if_pos hB, if_pos (e5.mpr hB), if_neg hA', if_pos hB']
  · have hA' : ¬ ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple m i j k → 0 < bookF X a b y i j k t := fun h => hA (e2.mpr h)
    have hB' : ¬ ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple m i j k → bookF X a b y i j k t < 0 := fun h => hB (e4.mpr h)
    rw [if_neg hA, if_neg (fun h => hA (e3.mp h)), if_neg hB, if_neg (fun h => hB (e5.mp h)), if_neg hA', if_neg hB']

end Laminar
