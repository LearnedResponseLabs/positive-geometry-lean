/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BookThm1
import Laminar.CornerCond2

/-! # Laminar, layer 6 (batch 4): the condition of `prop:corner` on a book

For a colouring of the book by the parity of the pages, the straddling triples around the spine are the book triples
(read in the order of the pages, or backwards), and the condition becomes the sign of `bookF`. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

lemma det4_swap (p q r s : Fin 3 → ℝ) : det4 p q r s = -det4 p r q s := by
  simp only [det4_eq_det3, det3, detR]
  simp
  ring

lemma negpow_eq (p : ℕ) : (-1 : ℝ) ^ p = if p % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd p with h | h
  · rw [h.neg_one_pow, if_pos (Nat.even_iff.mp h)]
  · rw [h.neg_one_pow, if_neg (by have := Nat.odd_iff.mp h; omega)]

lemma negpow_succ_eq_iff (p r : ℕ) : (-1 : ℝ) ^ (p + 1) = (-1) ^ (r + 1) ↔ p % 2 = r % 2 := by
  rw [negpow_eq, negpow_eq]
  split_ifs <;> constructor <;> intro h <;> first | rfl | (norm_num; done) | (norm_num at h; done) | omega

lemma negpow_succ_ne_iff (q p : ℕ) : (-1 : ℝ) ^ (q + 1) = -(-1) ^ (p + 1) ↔ q % 2 ≠ p % 2 := by
  rw [negpow_eq, negpow_eq]
  split_ifs <;> constructor <;> intro h <;> first | rfl | (norm_num; done) | (norm_num at h; done) | omega

variable {X : Config n 3} {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}

namespace BookData

lemma orient_self (X : Config n 3) (a b c : Fin n) : orient X ![a, b, c, c] = 0 := by
  simp [orient_eq_det3, det3, detR]; ring

lemma ang_iff (hD : BookData X a b y m) {p q : ℕ} (hp : p < m) (hq : q < m) :
    0 < orient X ![a, b, y p, y q] ↔
      (bookSign X a b y = 1 ∧ p < q) ∨ (bookSign X a b y = -1 ∧ q < p) := by
  constructor
  · intro h0
    rcases lt_trichotomy p q with h | h | h
    · have h1 := hD.pages_pos_lt h hq
      rcases hD.sigma_cases with hs | hs
      · exact Or.inl ⟨hs, h⟩
      · rw [hs] at h1; linarith
    · subst h; rw [orient_self] at h0; exact absurd h0 (lt_irrefl 0)
    · have h1 := hD.pages_pos_lt h hp
      rw [orient_swap_last] at h1
      rcases hD.sigma_cases with hs | hs
      · rw [hs] at h1; linarith
      · exact Or.inr ⟨hs, h⟩
  · rintro (⟨hs, h⟩ | ⟨hs, h⟩)
    · have h1 := hD.pages_pos_lt h hq
      rw [hs] at h1; linarith
    · have h1 := hD.pages_pos_lt h hp
      rw [orient_swap_last, hs] at h1; linarith

/-- The straddling triples of pages. -/
lemma pageStraddle (hD : BookData X a b y m) (c : Fin n → Bool) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (hsg : ∀ q < m, cornerSg c b (y q) = κ * (-1) ^ (q + 1)) {p q r : ℕ} (hp : p < m) (hq : q < m) (hr : r < m) :
    Straddling X c a b (y p) (y q) (y r) ↔
      0 < orient X ![a, b, y p, y q] ∧ 0 < orient X ![a, b, y q, y r] ∧ p % 2 = r % 2 ∧ q % 2 ≠ p % 2 := by
  have hκ0 : κ ≠ 0 := by rcases hκ with h | h <;> rw [h] <;> norm_num
  unfold Straddling AngLt
  rw [cornerSg_straddle c b (y p) (y q) (y r)]
  rw [hsg p hp, hsg q hq, hsg r hr]
  have e1 : κ * (-1 : ℝ) ^ (p + 1) = κ * (-1) ^ (r + 1) ↔ p % 2 = r % 2 := by
    rw [mul_right_inj' hκ0]; exact negpow_succ_eq_iff p r
  have e2 : κ * (-1 : ℝ) ^ (q + 1) = -(κ * (-1) ^ (p + 1)) ↔ q % 2 ≠ p % 2 := by
    rw [← mul_neg, mul_right_inj' hκ0]; exact negpow_succ_ne_iff q p
  rw [e1, e2]
  have h1 := hD.ne p hp
  have h2 := hD.ne q hq
  have h3 := hD.ne r hr
  constructor
  · rintro ⟨-, -, -, -, -, -, h4, h5, h6, h7⟩; exact ⟨h4, h5, h6, h7⟩
  · rintro ⟨h4, h5, h6, h7⟩; exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4, h5, h6, h7⟩

/-- **The condition of `prop:corner` on a book.** -/
lemma book_cond_iff (hD : BookData X a b y m) (c : Fin n → Bool) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (hc : c a ≠ c b) (hsg : ∀ q < m, cornerSg c b (y q) = κ * (-1) ^ (q + 1)) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    CornerCond X c a b t ↔ ∀ i j k, BookTriple m i j k → 0 < κ * bookF X a b y i j k t := by
  obtain ⟨g, hg⟩ := cornerHyp_exists hD.edge
  rw [cornerCond_iff2 c hc hg ht]
  constructor
  · intro H i j k hT
    obtain ⟨hij, hjk, hkm, hoij, hokj⟩ := hT
    have hjm : j < m := by omega
    have him : i < m := by omega
    have hodd1 := Nat.odd_iff.mp hoij
    have hodd2 := Nat.odd_iff.mp hokj
    have hpar1 : i % 2 = k % 2 := by omega
    have hpar2 : j % 2 ≠ i % 2 := by omega
    rcases hD.sigma_cases with hs | hs
    · have hstr := (hD.pageStraddle c hκ hsg him hjm hkm).mpr
        ⟨(hD.ang_iff him hjm).mpr (Or.inl ⟨hs, hij⟩), (hD.ang_iff hjm hkm).mpr (Or.inl ⟨hs, hjk⟩), hpar1, hpar2⟩
      have h := H _ _ _ hstr
      rw [hsg j hjm] at h
      unfold bookF
      rw [hs]
      have e : κ * ((-1 : ℝ) ^ (j + 1) * 1 * det4 (edgePt X a b t) (X (y i)) (X (y k)) (X (y j))) =
          κ * (-1) ^ (j + 1) * det4 (edgePt X a b t) (X (y i)) (X (y k)) (X (y j)) := by ring
      rw [e]; exact h
    · have hstr := (hD.pageStraddle c hκ hsg hkm hjm him).mpr
        ⟨(hD.ang_iff hkm hjm).mpr (Or.inr ⟨hs, hjk⟩), (hD.ang_iff hjm him).mpr (Or.inr ⟨hs, hij⟩), hpar1.symm,
          by omega⟩
      have h := H _ _ _ hstr
      rw [hsg j hjm, det4_swap (edgePt X a b t) (X (y k))] at h
      unfold bookF
      rw [hs]
      have e : κ * ((-1 : ℝ) ^ (j + 1) * (-1) * det4 (edgePt X a b t) (X (y i)) (X (y k)) (X (y j))) =
          κ * (-1) ^ (j + 1) * -det4 (edgePt X a b t) (X (y i)) (X (y k)) (X (y j)) := by ring
      rw [e]; exact h
  · intro H I J K hstr
    have hstr' := hstr
    obtain ⟨hIa, hIb, hJa, hJb, hKa, hKb, -, -, -, -⟩ := hstr'
    obtain ⟨p, hp, rfl⟩ : ∃ p < m, y p = I := by
      rcases hD.cover I with h | h | h
      · exact absurd h hIa
      · exact absurd h hIb
      · exact h
    obtain ⟨q, hq, rfl⟩ : ∃ q < m, y q = J := by
      rcases hD.cover J with h | h | h
      · exact absurd h hJa
      · exact absurd h hJb
      · exact h
    obtain ⟨r, hr, rfl⟩ : ∃ r < m, y r = K := by
      rcases hD.cover K with h | h | h
      · exact absurd h hKa
      · exact absurd h hKb
      · exact h
    obtain ⟨h1, h2, h3, h4⟩ := (hD.pageStraddle c hκ hsg hp hq hr).mp hstr
    rw [hsg q hq]
    rcases hD.sigma_cases with hs | hs
    · have hpq : p < q := by
        rcases (hD.ang_iff hp hq).mp h1 with h | h
        · exact h.2
        · rw [hs] at h; norm_num at h
      have hqr : q < r := by
        rcases (hD.ang_iff hq hr).mp h2 with h | h
        · exact h.2
        · rw [hs] at h; norm_num at h
      have hT : BookTriple m p q r := ⟨hpq, hqr, hr, by apply Nat.odd_iff.mpr; omega, by apply Nat.odd_iff.mpr; omega⟩
      have h := H p q r hT
      unfold bookF at h
      rw [hs] at h
      have e : κ * ((-1 : ℝ) ^ (q + 1) * 1 * det4 (edgePt X a b t) (X (y p)) (X (y r)) (X (y q))) =
          κ * (-1) ^ (q + 1) * det4 (edgePt X a b t) (X (y p)) (X (y r)) (X (y q)) := by ring
      rw [e] at h; exact h
    · have hqp : q < p := by
        rcases (hD.ang_iff hp hq).mp h1 with h | h
        · rw [hs] at h; norm_num at h
        · exact h.2
      have hrq : r < q := by
        rcases (hD.ang_iff hq hr).mp h2 with h | h
        · rw [hs] at h; norm_num at h
        · exact h.2
      have hT : BookTriple m r q p := ⟨hrq, hqp, hp, by apply Nat.odd_iff.mpr; omega, by apply Nat.odd_iff.mpr; omega⟩
      have h := H r q p hT
      unfold bookF at h
      rw [hs] at h
      rw [det4_swap (edgePt X a b t) (X (y p))]
      have e : κ * ((-1 : ℝ) ^ (q + 1) * (-1) * det4 (edgePt X a b t) (X (y r)) (X (y p)) (X (y q))) =
          κ * (-1) ^ (q + 1) * -det4 (edgePt X a b t) (X (y r)) (X (y p)) (X (y q)) := by ring
      rw [e] at h; exact h

end BookData

end Laminar
