/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CornerThm
import Laminar.CoexistOrientation
import Laminar.StackFacesGraph
import Laminar.StackFacesStacking

/-! # Laminar, layer 6 (batch 4): the facts about a realized book

A realized book is a stacking whose tiles are `{a, b, y i, y (i + 1)}`. The boundary faces `{e, y i, y (i + 1)}`, for
`e = a, b`, are supporting facets, which fixes the signs of the orientations; the spine `ab` is a hull edge. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- The hypotheses of `cor:books`. -/
structure BookData (X : Config n 3) (a b : Fin n) (y : ℕ → Fin n) (m : ℕ) : Prop where
  real : Realizes X (bookTiles a b y m)
  hab : a ≠ b
  hm : 2 ≤ m
  inj : ∀ i < m, ∀ j < m, y i = y j → i = j
  ne : ∀ i < m, y i ≠ a ∧ y i ≠ b

lemma orient_rot (X : Config n 3) (a b c d : Fin n) : orient X ![a, b, c, d] = orient X ![a, c, d, b] := by
  simp [orient_eq_det3, det3, detR]; ring

lemma orient_swap_last (X : Config n 3) (a b c d : Fin n) : orient X ![a, b, c, d] = -orient X ![a, b, d, c] := by
  simp [orient_eq_det3, det3, detR]; ring

lemma orient_swap_ends (X : Config n 3) (a b c d : Fin n) : orient X ![a, b, c, d] = -orient X ![d, b, c, a] := by
  simp [orient_eq_det3, det3, detR]; ring

lemma card4_of_ne {p q r s : Fin n} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ s) (h4 : q ≠ r) (h5 : q ≠ s)
    (h6 : r ≠ s) : ({p, q, r, s} : Finset (Fin n)).card = 4 := by
  simp [Finset.card_insert_of_notMem, h1, h2, h3, h4, h5, h6]

lemma mem_bookTiles {a b : Fin n} {y : ℕ → Fin n} {m : ℕ} {T : Finset (Fin n)} (hm : 1 ≤ m) :
    T ∈ bookTiles a b y m ↔ ∃ i, i + 1 < m ∧ ({a, b, y i, y (i + 1)} : Finset (Fin n)) = T := by
  unfold bookTiles
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩

lemma stacking_cover {X : Config n 3} {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : Stacking X S K) :
    ∀ x ∈ S, ∃ T ∈ K, x ∈ T := by
  induction h with
  | @simplex S hc => intro x hx; exact ⟨S, Finset.mem_singleton_self _, hx⟩
  | @stack S F K p h hp hb ih =>
    intro x hx
    rcases Finset.mem_insert.mp hx with hxp | hx
    · exact ⟨insert p F, Finset.mem_insert_self _ _, by rw [hxp]; exact Finset.mem_insert_self _ _⟩
    · obtain ⟨T, hT, hxT⟩ := ih x hx
      exact ⟨T, Finset.mem_insert_of_mem hT, hxT⟩

variable {X : Config n 3} {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}

namespace BookData

lemma gp (hD : BookData X a b y m) : GeneralPosition X := hD.real.1

lemma stack (hD : BookData X a b y m) : Stacking X Finset.univ (bookTiles a b y m) := hD.real.2

lemma cover (hD : BookData X a b y m) (x : Fin n) : x = a ∨ x = b ∨ ∃ i < m, y i = x := by
  obtain ⟨T, hT, hxT⟩ := stacking_cover hD.stack x (Finset.mem_univ x)
  obtain ⟨i, hi, rfl⟩ := (mem_bookTiles (by have := hD.hm; omega)).mp hT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
  rcases hxT with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨i, by omega, h.symm⟩)
  · exact Or.inr (Or.inr ⟨i + 1, hi, h.symm⟩)

lemma tile_mem (hD : BookData X a b y m) {i : ℕ} (hi : i + 1 < m) :
    ({a, b, y i, y (i + 1)} : Finset (Fin n)) ∈ bookTiles a b y m :=
  (mem_bookTiles (by have := hD.hm; omega)).mpr ⟨i, hi, rfl⟩

/-- The spine is a hull edge. -/
lemma edge (hD : BookData X a b y m) : HullFaceIn X Finset.univ {a, b} := by
  have hm := hD.hm
  refine (stackFaces_stacking_pairs X (by norm_num) hD.gp hD.stack a b).mpr
    ⟨{a, b, y 0, y 1}, hD.tile_mem (i := 0) (by omega), by simp, by simp⟩

lemma y_ne_y (hD : BookData X a b y m) {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i ≠ j) : y i ≠ y j :=
  fun h => hij (hD.inj i hi j hj h)

/-- The faces `{e, y i, y (i + 1)}` with `e` an end of the spine are supporting facets. -/
lemma facet (hD : BookData X a b y m) {e : Fin n} (he : e = a ∨ e = b) {i : ℕ} (hi : i + 1 < m) :
    ∃ g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, g (X e) = 0 ∧ g (X (y i)) = 0 ∧ g (X (y (i + 1))) = 0 ∧
      ∀ z, z ≠ e → z ≠ y i → z ≠ y (i + 1) → 0 < g (X z) := by
  have hm := hD.hm
  have hne_e : y i ≠ e ∧ y (i + 1) ≠ e := by
    rcases he with rfl | rfl
    · exact ⟨(hD.ne i (by omega)).1, (hD.ne (i + 1) hi).1⟩
    · exact ⟨(hD.ne i (by omega)).2, (hD.ne (i + 1) hi).2⟩
  have hii : y i ≠ y (i + 1) := hD.y_ne_y (by omega) hi (by omega)
  have hcard : ({e, y i, y (i + 1)} : Finset (Fin n)).card = 3 := by
    simp [Finset.card_insert_of_notMem, hne_e.1, hne_e.2, hii, Ne.symm hne_e.1, Ne.symm hne_e.2]
  have huniq : ∃! T, T ∈ bookTiles a b y m ∧ ({e, y i, y (i + 1)} : Finset (Fin n)) ⊆ T := by
    refine ⟨{a, b, y i, y (i + 1)}, ⟨hD.tile_mem hi, ?_⟩, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases he with rfl | rfl
      · rcases hx with h | h | h <;> simp [h]
      · rcases hx with h | h | h <;> simp [h]
    · rintro T ⟨hT, hGT⟩
      obtain ⟨j, hj, rfl⟩ := (mem_bookTiles (by omega)).mp hT
      have h1 : y i ∈ ({a, b, y j, y (j + 1)} : Finset (Fin n)) := hGT (by simp)
      have h2 : y (i + 1) ∈ ({a, b, y j, y (j + 1)} : Finset (Fin n)) := hGT (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hia := hD.ne i (by omega)
      have hib := hD.ne (i + 1) hi
      have hji : i = j ∨ i = j + 1 := by
        rcases h1 with h | h | h | h
        · exact absurd h hia.1
        · exact absurd h hia.2
        · exact Or.inl (hD.inj i (by omega) j (by omega) h)
        · exact Or.inr (hD.inj i (by omega) (j + 1) hj h)
      have hji' : i + 1 = j ∨ i = j := by
        rcases h2 with h | h | h | h
        · exact absurd h hib.1
        · exact absurd h hib.2
        · exact Or.inl (hD.inj (i + 1) hi j (by omega) h)
        · exact Or.inr (by have := hD.inj (i + 1) hi (j + 1) hj h; omega)
      have : i = j := by omega
      subst this
      rfl
  have hsup := (stacking_facets X hD.gp hD.stack {e, y i, y (i + 1)}).mpr ⟨hcard, huniq⟩
  obtain ⟨-, -, g, hg0, hgp⟩ := hsup
  refine ⟨g, hg0 e (by simp), hg0 _ (by simp), hg0 _ (by simp), fun z hz1 hz2 hz3 => hgp z (Finset.mem_univ z) ?_⟩
  simp [hz1, hz2, hz3]

end BookData

end Laminar
