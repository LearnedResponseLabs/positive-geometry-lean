/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BookBasic

/-! # Laminar, layer 6 (batch 4): the signs of a realized book

The consecutive orientations `[a y_i y_(i+1) b]` have one sign `σ`, the pages are in angular order around the spine, and
the plane of three consecutive pages has `a` and `b` on opposite sides. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- The angular order around a hull edge is transitive. -/
lemma edge_trans {X : Config n 3} {u v : Fin n} {g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hg : CornerHyp X u v g)
    {i j k : Fin n} (hi : i ≠ u ∧ i ≠ v) (hj : j ≠ u ∧ j ≠ v) (hk : k ≠ u ∧ k ≠ v)
    (h1 : 0 < orient X ![u, v, i, j]) (h2 : 0 < orient X ![u, v, j, k]) : 0 < orient X ![u, v, i, k] := by
  have hi' : i ∈ cornerLabels u v := mem_cornerLabels.mpr hi
  have hj' : j ∈ cornerLabels u v := mem_cornerLabels.mpr hj
  have hk' : k ∈ cornerLabels u v := mem_cornerLabels.mpr hk
  rw [orient_uv X u v i j (1 / 2)] at h1
  rw [orient_uv X u v j k (1 / 2)] at h2
  rw [orient_uv X u v i k (1 / 2)]
  have h := model_Dd_pos (cornerHyp_normal hg) (cornerHyp_gamma hg (1 / 2) hi') (cornerHyp_gamma hg (1 / 2) hj')
    (cornerHyp_gamma hg (1 / 2) hk') h1 h2
  have e : det3 (X v - X u) (cornerVec X u v (1 / 2) i) (cornerVec X u v (1 / 2) k) =
      det3 (cornerVec X u v (1 / 2) i) (cornerVec X u v (1 / 2) k) (X v - X u) := by
    simp only [det3, detR]; ring
  rw [e]; exact h

lemma sign_real_mul_pos {x s : ℝ} (hs : s ≠ 0) (h : SignType.sign x = SignType.sign s) :
    0 < ((SignType.sign s : SignType) : ℝ) * x := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · rw [sign_neg hneg] at h ⊢
    have : x < 0 := sign_eq_neg_one_iff.mp h
    simp; linarith
  · rw [sign_pos hpos] at h ⊢
    have : 0 < x := sign_eq_one_iff.mp h
    simpa using this

variable {X : Config n 3} {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}

namespace BookData

lemma ne_of (hD : BookData X a b y m) {i : ℕ} (hi : i < m) : y i ≠ a ∧ y i ≠ b := hD.ne i hi

lemma orient_ne (hD : BookData X a b y m) {p q r s : Fin n} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ s) (h4 : q ≠ r)
    (h5 : q ≠ s) (h6 : r ≠ s) : orient X ![p, q, r, s] ≠ 0 :=
  orient_ne_zero_of_injective X hD.gp h1 h2 h3 h4 h5 h6

/-- The facet `{e, y i, y (i+1)}` puts any two other labels on one side. -/
lemma face_sign (hD : BookData X a b y m) {e : Fin n} (he : e = a ∨ e = b) {i : ℕ} (hi : i + 1 < m)
    {d f : Fin n} (hd : d ≠ e ∧ d ≠ y i ∧ d ≠ y (i + 1)) (hf : f ≠ e ∧ f ≠ y i ∧ f ≠ y (i + 1)) :
    SignType.sign (orient X ![e, y i, y (i + 1), f]) = SignType.sign (orient X ![e, y i, y (i + 1), d]) := by
  have hm := hD.hm
  obtain ⟨g, h0, hP, hQ, hg⟩ := hD.facet he hi
  have hne_e : y i ≠ e ∧ y (i + 1) ≠ e := by
    rcases he with rfl | rfl
    · exact ⟨(hD.ne i (by omega)).1, (hD.ne (i + 1) hi).1⟩
    · exact ⟨(hD.ne i (by omega)).2, (hD.ne (i + 1) hi).2⟩
  have hii : y i ≠ y (i + 1) := hD.y_ne_y (by omega) hi (by omega)
  refine coexist_face_same_side X hD.gp e (y i) (y (i + 1)) d f ?_ g ?_ (hg d hd.1 hd.2.1 hd.2.2)
    (hg f hf.1 hf.2.1 hf.2.2)
  · exact card4_of_ne (Ne.symm hne_e.1) (Ne.symm hne_e.2) (Ne.symm hd.1) hii (Ne.symm hd.2.1) (Ne.symm hd.2.2)
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption

/-- Consecutive orientations have one sign. -/
lemma sign_step (hD : BookData X a b y m) {i : ℕ} (hi : i + 2 < m) :
    SignType.sign (orient X ![a, y i, y (i + 1), b]) = SignType.sign (orient X ![a, y (i + 1), y (i + 2), b]) := by
  have hm := hD.hm
  have hPa := hD.ne i (by omega)
  have hQa := hD.ne (i + 1) (by omega)
  have hRa := hD.ne (i + 2) hi
  have hPQ := hD.y_ne_y (i := i) (j := i + 1) (by omega) (by omega) (by omega)
  have hPR := hD.y_ne_y (i := i) (j := i + 2) (by omega) hi (by omega)
  have hQR := hD.y_ne_y (i := i + 1) (j := i + 2) (by omega) hi (by omega)
  have s1 := hD.face_sign (e := a) (Or.inl rfl) (i := i) (by omega) (d := b) (f := y (i + 2))
    ⟨hD.hab.symm, hPa.2.symm, hQa.2.symm⟩ ⟨hRa.1, hPR.symm, hQR.symm⟩
  have s2 := hD.face_sign (e := a) (Or.inl rfl) (i := i + 1) (by omega) (d := b) (f := y i)
    ⟨hD.hab.symm, hQa.2.symm, hRa.2.symm⟩ ⟨hPa.1, hPQ, hPR⟩
  have e : i + 1 + 1 = i + 2 := rfl
  rw [e] at s2
  rw [← s1, orient_rot X a (y i) (y (i + 1)) (y (i + 2)), s2]

/-- Facet at `a`: `sign [a y_i y_(i+1) y_(i+2)] = sign [a y_i y_(i+1) b]`. -/
lemma sign_alpha (hD : BookData X a b y m) {i : ℕ} (hi : i + 2 < m) :
    SignType.sign (orient X ![a, y i, y (i + 1), y (i + 2)]) = SignType.sign (orient X ![a, y i, y (i + 1), b]) := by
  have hm := hD.hm
  have hPa := hD.ne i (by omega)
  have hQa := hD.ne (i + 1) (by omega)
  have hRa := hD.ne (i + 2) hi
  have hPR := hD.y_ne_y (i := i) (j := i + 2) (by omega) hi (by omega)
  have hQR := hD.y_ne_y (i := i + 1) (j := i + 2) (by omega) hi (by omega)
  exact hD.face_sign (e := a) (Or.inl rfl) (i := i) (by omega) (d := b) (f := y (i + 2))
    ⟨hD.hab.symm, hPa.2.symm, hQa.2.symm⟩ ⟨hRa.1, hPR.symm, hQR.symm⟩

/-- Facet at `b`: `sign [b y_i y_(i+1) y_(i+2)] = - sign [a y_i y_(i+1) b]`. -/
lemma sign_beta (hD : BookData X a b y m) {i : ℕ} (hi : i + 2 < m) :
    SignType.sign (orient X ![b, y i, y (i + 1), y (i + 2)]) = -SignType.sign (orient X ![a, y i, y (i + 1), b]) := by
  have hm := hD.hm
  have hPa := hD.ne i (by omega)
  have hQa := hD.ne (i + 1) (by omega)
  have hRa := hD.ne (i + 2) hi
  have hPR := hD.y_ne_y (i := i) (j := i + 2) (by omega) hi (by omega)
  have hQR := hD.y_ne_y (i := i + 1) (j := i + 2) (by omega) hi (by omega)
  have s := hD.face_sign (e := b) (Or.inr rfl) (i := i) (by omega) (d := a) (f := y (i + 2))
    ⟨hD.hab, hPa.1.symm, hQa.1.symm⟩ ⟨hRa.2, hPR.symm, hQR.symm⟩
  rw [s, orient_swap_ends X a (y i) (y (i + 1)) b, Left.sign_neg, neg_neg]

lemma orient_first_ne (hD : BookData X a b y m) : orient X ![a, y 0, y 1, b] ≠ 0 := by
  have hm := hD.hm
  exact hD.orient_ne (hD.ne 0 (by omega)).1.symm (hD.ne 1 (by omega)).1.symm hD.hab
    (hD.y_ne_y (i := 0) (j := 1) (by omega) (by omega) (by omega)) (hD.ne 0 (by omega)).2
    (hD.ne 1 (by omega)).2

/-- Every consecutive orientation has the sign of the first. -/
lemma sign_all (hD : BookData X a b y m) {i : ℕ} (hi : i + 1 < m) :
    SignType.sign (orient X ![a, y i, y (i + 1), b]) = SignType.sign (orient X ![a, y 0, y 1, b]) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := hD.sign_step (i := i) (by omega)
    exact h2.symm.trans h1

lemma bookSign_eq (hD : BookData X a b y m) :
    bookSign X a b y = ((SignType.sign (orient X ![a, y 0, y 1, b]) : SignType) : ℝ) := rfl

lemma sigma_cases (hD : BookData X a b y m) : bookSign X a b y = 1 ∨ bookSign X a b y = -1 := by
  have h0 := hD.orient_first_ne
  rw [bookSign_eq hD]
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · right; rw [sign_neg hneg]; simp
  · left; rw [sign_pos hpos]; simp

lemma sigma_step (hD : BookData X a b y m) {i : ℕ} (hi : i + 1 < m) :
    0 < bookSign X a b y * orient X ![a, y i, y (i + 1), b] := by
  have h0 := hD.orient_first_ne
  rw [bookSign_eq hD]
  exact sign_real_mul_pos h0 (hD.sign_all hi)

lemma alpha_pos (hD : BookData X a b y m) {i : ℕ} (hi : i + 2 < m) :
    0 < bookSign X a b y * orient X ![a, y i, y (i + 1), y (i + 2)] := by
  have h0 := hD.orient_first_ne
  rw [bookSign_eq hD]
  exact sign_real_mul_pos h0 ((hD.sign_alpha hi).trans (hD.sign_all (by omega)))

lemma beta_neg (hD : BookData X a b y m) {i : ℕ} (hi : i + 2 < m) :
    bookSign X a b y * orient X ![b, y i, y (i + 1), y (i + 2)] < 0 := by
  have h0 := hD.orient_first_ne
  have h1 : SignType.sign (orient X ![b, y i, y (i + 1), y (i + 2)]) =
      SignType.sign (-orient X ![a, y 0, y 1, b]) := by
    rw [hD.sign_beta hi, hD.sign_all (i := i) (by omega), Left.sign_neg]
  have := sign_real_mul_pos (neg_ne_zero.mpr h0) h1
  rw [Left.sign_neg] at this
  rw [bookSign_eq hD]
  push_cast at this
  linarith

lemma signed_trans (hD : BookData X a b y m) {p q r : ℕ} (hp : p < m) (hq : q < m) (hr : r < m)
    (h1 : 0 < bookSign X a b y * orient X ![a, b, y p, y q])
    (h2 : 0 < bookSign X a b y * orient X ![a, b, y q, y r]) :
    0 < bookSign X a b y * orient X ![a, b, y p, y r] := by
  obtain ⟨g, hg⟩ := cornerHyp_exists hD.edge
  rcases hD.sigma_cases with hs | hs
  · rw [hs] at h1 h2 ⊢
    simp only [one_mul] at h1 h2 ⊢
    exact edge_trans hg (hD.ne p hp) (hD.ne q hq) (hD.ne r hr) h1 h2
  · rw [hs] at h1 h2 ⊢
    have h1' : 0 < orient X ![a, b, y q, y p] := by rw [orient_swap_last]; linarith
    have h2' : 0 < orient X ![a, b, y r, y q] := by rw [orient_swap_last]; linarith
    have := edge_trans hg (hD.ne r hr) (hD.ne q hq) (hD.ne p hp) h2' h1'
    rw [orient_swap_last] at this
    linarith

lemma pages_pos (hD : BookData X a b y m) {i d : ℕ} (hi : i + d + 1 < m) :
    0 < bookSign X a b y * orient X ![a, b, y i, y (i + d + 1)] := by
  induction d with
  | zero =>
    have := hD.sigma_step (i := i) (by omega)
    simp only [Nat.add_zero]
    rw [orient_rot X a b (y i) (y (i + 1))]
    exact this
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := hD.sigma_step (i := i + d + 1) (by omega)
    rw [← orient_rot X a b (y (i + d + 1)) (y (i + d + 1 + 1))] at h2
    have e : i + (d + 1) + 1 = i + d + 1 + 1 := by omega
    rw [e]
    exact hD.signed_trans (by omega) (by omega) (by omega) h1 h2

lemma pages_pos_lt (hD : BookData X a b y m) {i k : ℕ} (hik : i < k) (hk : k < m) :
    0 < bookSign X a b y * orient X ![a, b, y i, y k] := by
  have := hD.pages_pos (i := i) (d := k - i - 1) (by omega)
  have e : i + (k - i - 1) + 1 = k := by omega
  rwa [e] at this

end BookData

end Laminar
