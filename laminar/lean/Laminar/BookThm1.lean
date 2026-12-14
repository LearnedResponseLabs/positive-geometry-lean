/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BookSigns

/-! # Laminar, layer 6 (batch 4): `cor:books`, the pages and the crossings -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

lemma sigma_sq {X : Config n 3} {a b : Fin n} {y : ℕ → Fin n} {m : ℕ} (hD : BookData X a b y m) :
    bookSign X a b y * bookSign X a b y = 1 := by
  rcases hD.sigma_cases with h | h <;> rw [h] <;> norm_num

/-- **The pages of a book are in angular order** (`cor:books`): `[a y_i y_k b]` has one sign, `σ`, for all pages
`i < k`. -/
theorem book_pages_angular (X : Config n 3) {a b : Fin n} {y : ℕ → Fin n} {m : ℕ} (hX : Realizes X (bookTiles a b y m))
    (hab : a ≠ b) (hm : 2 ≤ m) (hy : ∀ i < m, ∀ j < m, y i = y j → i = j) (hya : ∀ i < m, y i ≠ a ∧ y i ≠ b) :
    ∀ i k i' k', i < k → k < m → i' < k' → k' < m →
      0 < orient X ![a, y i, y k, b] * orient X ![a, y i', y k', b] := by
  have hD : BookData X a b y m := ⟨hX, hab, hm, hy, hya⟩
  intro i k i' k' hik hkm hik' hkm'
  have h1 := hD.pages_pos_lt hik hkm
  have h2 := hD.pages_pos_lt hik' hkm'
  rw [← orient_rot X a b (y i) (y k), ← orient_rot X a b (y i') (y k')]
  have hs := sigma_sq hD
  have e : (bookSign X a b y * orient X ![a, b, y i, y k]) * (bookSign X a b y * orient X ![a, b, y i', y k']) =
      orient X ![a, b, y i, y k] * orient X ![a, b, y i', y k'] := by
    calc _ = (bookSign X a b y * bookSign X a b y) * (orient X ![a, b, y i, y k] * orient X ![a, b, y i', y k']) := by
          ring
      _ = _ := by rw [hs, one_mul]
  rw [← e]
  exact mul_pos h1 h2

/-- **The crossings of the spine** (`cor:books`): the plane through three consecutive pages crosses the open spine. -/
theorem book_crossing_mem (X : Config n 3) {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}
    (hX : Realizes X (bookTiles a b y m)) (hab : a ≠ b) (hm : 2 ≤ m) (hy : ∀ i < m, ∀ j < m, y i = y j → i = j)
    (hya : ∀ i < m, y i ≠ a ∧ y i ≠ b) :
    ∀ i, i + 2 < m → bookT X a b y i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hD : BookData X a b y m := ⟨hX, hab, hm, hy, hya⟩
  intro i hi
  have ha := hD.alpha_pos hi
  have hb := hD.beta_neg hi
  have hs := sigma_sq hD
  have hopp : orient X ![a, y i, y (i + 1), y (i + 2)] * orient X ![b, y i, y (i + 1), y (i + 2)] < 0 := by
    have e : orient X ![a, y i, y (i + 1), y (i + 2)] * orient X ![b, y i, y (i + 1), y (i + 2)] =
        (bookSign X a b y * orient X ![a, y i, y (i + 1), y (i + 2)]) *
          (bookSign X a b y * orient X ![b, y i, y (i + 1), y (i + 2)]) := by
      calc _ = (1 : ℝ) * (orient X ![a, y i, y (i + 1), y (i + 2)] * orient X ![b, y i, y (i + 1), y (i + 2)]) := by
            ring
        _ = _ := by rw [← hs]; ring
    rw [e]
    exact mul_neg_of_pos_of_neg ha hb
  obtain ⟨h1, h2, -⟩ := corner_unit_of_opposite hopp
  exact ⟨h1, h2⟩

/-- The Grassmann–Plücker identity behind the order of the crossings. -/
lemma book_plucker (X : Config n 3) (a b P Q R S : Fin n) :
    orient X ![a, P, Q, R] * orient X ![b, Q, R, S] - orient X ![a, Q, R, S] * orient X ![b, P, Q, R] =
      orient X ![a, b, Q, R] * orient X ![P, Q, R, S] := by
  simp only [orient_eq_det3, det3, detR]
  simp
  ring

/-- **The order of the crossings** (`cor:books`, three-term Grassmann–Plücker):
`sgn(t_(i+1) - t_i) = sgn[a b y_(i+1) y_(i+2)] sgn[y_i y_(i+1) y_(i+2) y_(i+3)]`. -/
theorem book_crossing_order (X : Config n 3) {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}
    (hX : Realizes X (bookTiles a b y m)) (hab : a ≠ b) (hm : 2 ≤ m) (hy : ∀ i < m, ∀ j < m, y i = y j → i = j)
    (hya : ∀ i < m, y i ≠ a ∧ y i ≠ b) :
    ∀ i, i + 3 < m →
      SignType.sign (bookT X a b y (i + 1) - bookT X a b y i) =
        SignType.sign (orient X ![a, b, y (i + 1), y (i + 2)]) *
          SignType.sign (orient X ![y i, y (i + 1), y (i + 2), y (i + 3)]) := by
  have hD : BookData X a b y m := ⟨hX, hab, hm, hy, hya⟩
  intro i hi
  have ha := hD.alpha_pos (i := i) (by omega)
  have hb := hD.beta_neg (i := i) (by omega)
  have ha' := hD.alpha_pos (i := i + 1) (by omega)
  have hb' := hD.beta_neg (i := i + 1) (by omega)
  have e1 : i + 1 + 1 = i + 2 := rfl
  have e2 : i + 1 + 2 = i + 3 := rfl
  rw [e2, e1] at ha' hb'
  have hs := sigma_sq hD
  set α := orient X ![a, y i, y (i + 1), y (i + 2)] with hα
  set β := orient X ![b, y i, y (i + 1), y (i + 2)] with hβ
  set α' := orient X ![a, y (i + 1), y (i + 2), y (i + 3)] with hα'
  set β' := orient X ![b, y (i + 1), y (i + 2), y (i + 3)] with hβ'
  set σ := bookSign X a b y with hσ
  have hd1 : 0 < σ * (α - β) := by nlinarith
  have hd2 : 0 < σ * (α' - β') := by nlinarith
  have hden : 0 < (α' - β') * (α - β) := by
    have : (α' - β') * (α - β) = (σ * (α' - β')) * (σ * (α - β)) := by
      calc _ = (1 : ℝ) * ((α' - β') * (α - β)) := by ring
        _ = _ := by rw [← hs]; ring
    rw [this]; exact mul_pos hd2 hd1
  have hne1 : α - β ≠ 0 := by
    intro h; rw [h] at hd1; simp at hd1
  have hne2 : α' - β' ≠ 0 := by
    intro h; rw [h] at hd2; simp at hd2
  have hT : bookT X a b y (i + 1) - bookT X a b y i = (α * β' - α' * β) / ((α' - β') * (α - β)) := by
    unfold bookT
    rw [e1]
    show α' / (α' - β') - α / (α - β) = _
    rw [div_sub_div _ _ hne2 hne1, div_left_inj' (mul_ne_zero hne2 hne1)]
    ring
  have hpl := book_plucker X a b (y i) (y (i + 1)) (y (i + 2)) (y (i + 3))
  rw [hT]
  have hnum : α * β' - α' * β = orient X ![a, b, y (i + 1), y (i + 2)] *
      orient X ![y i, y (i + 1), y (i + 2), y (i + 3)] := hpl
  rw [hnum, div_eq_mul_inv, coexist_sign_mul_pos (inv_pos.mpr hden), sign_mul]

end Laminar
