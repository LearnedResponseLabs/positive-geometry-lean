/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CellInterior
noncomputable section
open scoped Matrix
namespace Laminar
variable {k : ℕ}

lemma sideForm_affineMap (X : Config (k + 2) k) {i j : Fin (k + 2)} (hij : i ≠ j) :
    ∃ f : (Fin k → ℝ) →ᵃ[ℝ] ℝ, ∀ y, f y = sideForm X hij y := by
  obtain ⟨a, b, hab⟩ := sideForm_affine_repr X hij
  refine ⟨(dotProductBilin ℝ ℝ a).toAffineMap + AffineMap.const ℝ _ b, ?_⟩
  intro y
  exact (hab y).symm

lemma sideForm_other_label (X : Config (k + 2) k) {i j : Fin (k + 2)} (hij : i ≠ j)
    {m : Fin (k + 2)} (hi : m ≠ i) (hj : m ≠ j) : sideForm X hij (X m) = 0 := by
  obtain ⟨r, rfl⟩ : m ∈ Set.range (othersOf hij) := by rw [range_othersOf]; exact ⟨hi, hj⟩
  exact sideForm_others X hij r

/-- One nonzero vertex value and zeros at the others cannot vanish in relative interior. -/
lemma avoids_of_one_label (X : Config (k + 2) k) {i j : Fin (k + 2)} (hij : i ≠ j)
    (Fs : Finset (Fin (k+2))) {a : Fin (k+2)} (ha : a ∈ Fs)
    (hne : sideForm X hij (X a) ≠ 0)
    (hz : ∀ m ∈ Fs, m ≠ a → sideForm X hij (X m) = 0) : Avoids X hij Fs := by
  obtain ⟨f, hf⟩ := sideForm_affineMap X hij
  have hp : X a ∈ convexHull ℝ (X '' (Fs : Set (Fin (k+2)))) :=
    subset_convexHull ℝ _ ⟨a, ha, rfl⟩
  have hpos (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hg : 0 < g (X a))
      (hgz : ∀ m ∈ Fs, m ≠ a → g (X m) = 0) :
      ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ (X '' (Fs : Set (Fin (k+2))))), 0 < g y := by
    apply fun y hy => affine_pos_on_intrinsicInterior g ?_ hp hg hy
    apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage g)
    rintro _ ⟨m, hm, rfl⟩
    by_cases hma : m = a
    · simpa [hma] using hg.le
    · simp [hgz m hm hma]
  intro y hy
  rcases lt_or_gt_of_ne hne with hn | hn
  · have := hpos (-f) (by simpa [hf] using hn)
      (by intro m hm hma; simp [hf, hz m hm hma]) y hy
    simpa [hf] using (ne_of_lt (show sideForm X hij y < 0 by simpa [hf] using this))
  · have h := hpos f (by simpa [hf] using hn)
      (by intro m hm hma; simpa [hf] using hz m hm hma) y hy
    exact ne_of_gt (by simpa [hf] using h)

theorem avoids_iff (X : Config (k + 2) k) (hgp : GeneralPosition X) {i j : Fin (k + 2)} (hij : i ≠ j)
    (hs : SplitPair X hij) (Fs : Finset (Fin (k + 2))) (hF : Supporting X Fs) :
    Avoids X hij Fs ↔ ¬ (i ∈ Fs ∧ j ∈ Fs) := by
  constructor
  · intro hav ⟨hi, hj⟩
    obtain ⟨f, hf⟩ := sideForm_affineMap X hij
    have hi' : X i ∈ convexHull ℝ (X '' (Fs : Set (Fin (k+2)))) :=
      subset_convexHull ℝ _ ⟨i, hi, rfl⟩
    have hj' : X j ∈ convexHull ℝ (X '' (Fs : Set (Fin (k+2)))) :=
      subset_convexHull ℝ _ ⟨j, hj, rfl⟩
    have hfs : f (X i) * f (X j) < 0 := by simpa only [hf, SplitPair] using hs
    rcases mul_neg_iff.mp hfs with h | h
    · obtain ⟨y, hy, he⟩ := affine_zero_in_intrinsicInterior f (convex_convexHull ℝ _) hj' hi' h.2 h.1
      exact hav y hy (by simpa only [hf] using he)
    · obtain ⟨y, hy, he⟩ := affine_zero_in_intrinsicInterior f (convex_convexHull ℝ _) hi' hj' h.1 h.2
      exact hav y hy (by simpa only [hf] using he)
  · intro hnot
    by_cases hi : i ∈ Fs
    · have hj : j ∉ Fs := fun hj => hnot ⟨hi, hj⟩
      exact avoids_of_one_label X hij Fs hi (sideForm_ne_zero X hgp hij).1
        (fun m hm hmi => sideForm_other_label X hij hmi (fun hmj => hj (hmj ▸ hm)))
    · by_cases hj : j ∈ Fs
      · exact avoids_of_one_label X hij Fs hj (sideForm_ne_zero X hgp hij).2
          (fun m hm hmj => sideForm_other_label X hij (fun hmi => hi (hmi ▸ hm)) hmj)
      · have := hF.2 i j hij hi hj
        exact (not_lt_of_gt this hs).elim
end Laminar
