/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BisectionSplits
import Laminar.CellAvoidance
noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma gp_span (X : Config n k) (hgp : GeneralPosition X) (S : Finset (Fin n))
    (hS : k + 1 ≤ S.card) : affineSpan ℝ (X '' (S : Set (Fin n))) = ⊤ := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
  have hi := hgp T (by omega)
  have ht : affineSpan ℝ (Set.range (fun i : T => X i)) = ⊤ :=
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa using hT)
  apply top_unique
  rw [← ht]
  apply affineSpan_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i, hTS i.property, rfl⟩

lemma gp_hull_interior (X : Config n k) (hgp : GeneralPosition X) (S : Finset (Fin n))
    (hS : k + 1 ≤ S.card) : (interior (convexHull ℝ (X '' (S : Set (Fin n))))).Nonempty := by
  apply (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr
  rw [affineSpan_convexHull]
  exact gp_span X hgp S hS

lemma affine_combo (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin k → ℝ) (a b : ℝ)
    (hab : a + b = 1) : g (a • x + b • y) = a * g x + b * g y := by
  rw [g.decomp]
  simp only [Pi.add_apply, map_add, map_smul, smul_eq_mul]
  nlinarith [congrArg (fun t : ℝ => t * g 0) hab]

/-- A supporting affine form cuts out precisely the hull of its zero vertices. -/
lemma hull_zero_cut (X : Config n k) (S : Finset (Fin n)) (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hg : ∀ a ∈ S, 0 ≤ g (X a)) {y : Fin k → ℝ}
    (hy : y ∈ convexHull ℝ (X '' (S : Set (Fin n)))) (hz : g y = 0) :
    y ∈ convexHull ℝ (X '' (↑(S.filter fun a => g (X a) = 0) : Set (Fin n))) := by
  classical
  let H := convexHull ℝ (X '' (↑(S.filter fun a => g (X a) = 0) : Set (Fin n)))
  have hc : Convex ℝ {z | 0 ≤ g z ∧ (g z = 0 → z ∈ H)} := by
    intro x hx z hzz a b ha hb hab
    have he := affine_combo g x z a b hab
    refine ⟨by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hzz.1], ?_⟩
    intro hh
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using hzz.2 (by simpa [ha0, hb1] using hh)
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simpa [hb0, ha1] using hx.2 (by simpa [hb0, ha1] using hh)
    have hx0 : g x = 0 := by nlinarith [hx.1, hzz.1, lt_of_le_of_ne ha (Ne.symm ha0), mul_nonneg hb hzz.1]
    have hz0 : g z = 0 := by nlinarith [hx.1, hzz.1, lt_of_le_of_ne hb (Ne.symm hb0), mul_nonneg ha hx.1]
    exact (convex_convexHull ℝ _) (hx.2 hx0) (hzz.2 hz0) ha hb hab
  have hs : X '' (S : Set (Fin n)) ⊆ {z | 0 ≤ g z ∧ (g z = 0 → z ∈ H)} := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨hg a ha, fun h => subset_convexHull ℝ _ ⟨a, Finset.mem_filter.mpr ⟨ha, h⟩, rfl⟩⟩
  exact (convexHull_min hs hc hy).2 hz

/-- At most `k` labels can lie on a nonconstant affine hyperplane. -/
lemma gp_zero_card (X : Config n k) (hgp : GeneralPosition X)
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hg : g ≠ 0) :
    (Finset.univ.filter fun a => g (X a) = 0).card ≤ k := by
  classical
  by_contra hn
  have hs := gp_span X hgp (Finset.univ.filter fun a => g (X a) = 0) (by omega)
  apply hg
  apply AffineMap.ext_on hs
  rintro _ ⟨a, ha, rfl⟩
  exact (Finset.mem_filter.mp ha).2

/-- Forms through the complementary labels are scalar multiples, including dimension zero. -/
lemma form_multiple_side (X : Config (k+2) k) (hgp : GeneralPosition X)
    {i j : Fin (k+2)} (hij : i ≠ j) (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hz : ∀ m, m ≠ i → m ≠ j → g (X m) = 0) :
    ∃ r : ℝ, ∀ y, g y = r * sideForm X hij y := by
  classical
  obtain ⟨f, hf⟩ := sideForm_affineMap X hij
  let r := g (X i) / sideForm X hij (X i)
  have he : g = r • f := by
    apply AffineMap.ext_on (gp_span X hgp (Finset.univ.erase j) (by simp))
    rintro _ ⟨m, hm, rfl⟩
    change g (X m) = r * f (X m)
    rw [hf]
    by_cases hmi : m = i
    · subst m
      exact (div_mul_cancel₀ _ (sideForm_ne_zero X hgp hij).1).symm
    · rw [hz m hmi (Finset.mem_erase.mp hm).1,
        sideForm_other_label X hij hmi (Finset.mem_erase.mp hm).1, mul_zero]
  exact ⟨r, fun y => by rw [he]; change r * f y = _; rw [hf]⟩
end Laminar
