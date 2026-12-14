/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistDefs
import Laminar.Geometry
import Laminar.FormsRows

noncomputable section
open Classical
open scoped Matrix
namespace Laminar
variable {n : ℕ}

lemma coexist_orient_noninjective (X : Config n 3) (q : Fin 4 → Fin n)
    (hq : ¬ Function.Injective q) : orient X q = 0 := by
  simp only [Function.Injective, not_forall, Classical.not_imp] at hq
  obtain ⟨i, j, he, hij⟩ := hq
  apply Matrix.det_zero_of_row_eq hij
  funext l
  simp [homog, Function.comp_def, he]

/-- Orientation is affine in one labelled point, including quadruples with
repeated labels (whose determinants vanish identically). -/
lemma coexist_orient_update_affine (X : Config n 3) (p : Fin n) (x y : Fin 3 → ℝ)
    (t : ℝ) (q : Fin 4 → Fin n) :
    orient (Function.update X p ((1-t) • x + t • y)) q =
      (1-t) * orient (Function.update X p x) q + t * orient (Function.update X p y) q := by
  by_cases hq : Function.Injective q
  · by_cases hex : ∃ j, q j = p
    · obtain ⟨j, hj⟩ := hex
      have hcomp (z : Fin 3 → ℝ) : (Function.update X p z) ∘ q = Function.update (X ∘ q) j z := by
        funext i
        by_cases hi : i = j
        · subst i
          simp [Function.comp_def, hj]
        · have hqi : q i ≠ p := fun he => hi (hq (he.trans hj.symm))
          simp [Function.comp_def, hi, hqi]
      have hrow : Fin.cons 1 ((1-t) • x + t • y) =
          (1-t) • Fin.cons 1 x + t • Fin.cons 1 y := by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simp
      change (homog ((Function.update X p ((1-t) • x + t • y)) ∘ q)).det =
        (1-t) * (homog ((Function.update X p x) ∘ q)).det +
          t * (homog ((Function.update X p y) ∘ q)).det
      simp only [hcomp, forms_homog_update]
      rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
    · have hcomp (z : Fin 3 → ℝ) : (Function.update X p z) ∘ q = X ∘ q := by
        funext i
        exact Function.update_of_ne (fun hh => hex ⟨i, hh⟩) z X
      change (homog ((Function.update X p ((1-t) • x + t • y)) ∘ q)).det =
        (1-t) * (homog ((Function.update X p x) ∘ q)).det +
          t * (homog ((Function.update X p y) ∘ q)).det
      simp only [hcomp]
      ring
  · rw [coexist_orient_noninjective _ q hq, coexist_orient_noninjective _ q hq,
      coexist_orient_noninjective _ q hq]
    ring

lemma coexist_mix_pos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1-t) * x + t * y := by
  rcases eq_or_lt_of_le ht with he | he
  · rw [← he]
    simpa using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) hx.le) (mul_pos he hy)

lemma coexist_sign_mix {x y t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hxy : SignType.sign x = SignType.sign y) :
    SignType.sign ((1-t) * x + t * y) = SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hp := coexist_mix_pos (neg_pos.mpr hx) (neg_pos.mpr hy) ht ht1
      rw [sign_neg (by linarith : (1-t) * x + t * y < 0), sign_neg hx]
    · simp [sign_neg hx] at hxy
    · simp [sign_neg hx, sign_pos hy] at hxy
  · have hy : y = 0 := by
      rcases lt_trichotomy y 0 with hy | hy | hy
      · simp [sign_neg hy] at hxy
      · exact hy
      · simp [sign_pos hy] at hxy
    simp [hy]
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [sign_pos hx, sign_neg hy] at hxy
    · simp [sign_pos hx] at hxy
    · rw [sign_pos (coexist_mix_pos hx hy ht ht1), sign_pos hx]

lemma FillPersists.refl (K : Finset (Finset (Fin n))) (X : Config n 3) : FillPersists K X X := by
  exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

lemma coexist_fill_update_segment (K : Finset (Finset (Fin n))) (X B : Config n 3)
    (p : Fin n) (x y : Fin 3 → ℝ)
    (hx : FillPersists K X (Function.update B p x)) (hy : FillPersists K X (Function.update B p y))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    FillPersists K X (Function.update B p ((1-t) • x + t • y)) := by
  have hsign (q : Fin 4 → Fin n)
      (h₁ : SignType.sign (orient (Function.update B p x) q) = SignType.sign (orient X q))
      (h₂ : SignType.sign (orient (Function.update B p y) q) = SignType.sign (orient X q)) :
      SignType.sign (orient (Function.update B p ((1-t) • x + t • y)) q) = SignType.sign (orient X q) := by
    rw [coexist_orient_update_affine]
    exact (coexist_sign_mix ht.1 ht.2 (h₁.trans h₂.symm)).trans h₁
  exact ⟨fun a b c d hT => hsign _ (hx.1 a b c d hT) (hy.1 a b c d hT),
    fun a b c d hF hu hd => hsign _ (hx.2 a b c d hF hu hd) (hy.2 a b c d hF hu hd)⟩

/-- The region of positions of a single label preserving the prescribed fill
signs is convex. This supplies the two endpoint segments in the path induction. -/
lemma coexist_fill_update_convex (K : Finset (Finset (Fin n))) (X B : Config n 3) (p : Fin n) :
    Convex ℝ {z | FillPersists K X (Function.update B p z)} := by
  intro x hx y hy a b ha hb hab
  have he : 1 - b = a := by linarith
  simpa only [he, Set.mem_setOf_eq] using coexist_fill_update_segment K X B p x y hx hy
    (show b ∈ Set.Icc (0 : ℝ) 1 from ⟨hb, by linarith⟩)

end Laminar
