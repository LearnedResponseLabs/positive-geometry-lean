/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SeparatorDefs
import Laminar.BisectionAffine
import Mathlib.Analysis.Convex.Join

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma labels_hull_mono (X : Config n k) {S T : Finset (Fin n)} (h : S ⊆ T) :
    convexHull ℝ (X '' (S : Set (Fin n))) ⊆ convexHull ℝ (X '' (T : Set (Fin n))) :=
  convexHull_mono (Set.image_mono h)

lemma hull_form_zero (X : Config n k) (T : Finset (Fin n))
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hz : ∀ a ∈ T, g (X a) = 0) :
    ∀ y ∈ convexHull ℝ (X '' (T : Set (Fin n))), g y = 0 := by
  apply convexHull_min ?_ ((convex_singleton (0 : ℝ)).affine_preimage g)
  rintro _ ⟨a, ha, rfl⟩
  exact hz a ha

/-- A segment can be clipped at the zero of an affine form. -/
lemma segment_clip_nonneg (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    {C A : Set (Fin k → ℝ)} (hC : Convex ℝ C) (hA : Convex ℝ A)
    (hcut : ∀ z ∈ C, g z = 0 → z ∈ A)
    {x y z : Fin k → ℝ} (hx : x ∈ A) (hxC : x ∈ C) (hyC : y ∈ C)
    (hxg : 0 ≤ g x) (hyg : g y < 0) (hz : z ∈ segment ℝ x y) (hzg : 0 ≤ g z) : z ∈ A := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  rw [affine_combo g x y a b hab] at hzg
  by_cases hx0 : g x = 0
  · have hb0 : b = 0 := by nlinarith
    have ha1 : a = 1 := by linarith
    simpa [hb0, ha1] using hx
  have hxp : 0 < g x := lt_of_le_of_ne hxg (Ne.symm hx0)
  have hd : 0 < g x - g y := by linarith
  let u := -g y / (g x - g y)
  let v := g x / (g x - g y)
  have hu : 0 ≤ u := div_nonneg (by linarith) hd.le
  have hv : 0 ≤ v := div_nonneg hxp.le hd.le
  have huv : u + v = 1 := by dsimp [u, v]; field_simp; ring
  have hc : u • x + v • y ∈ A := by
    apply hcut _ (hC hxC hyC hu hv huv)
    rw [affine_combo g x y u v huv]
    dsimp [u, v]
    field_simp
    ring
  let t := b * (g x - g y) / g x
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    apply (div_le_one hxp).mpr
    nlinarith
  have he : (1-t) • x + t • (u • x + v • y) = a • x + b • y := by
    dsimp [t, u, v]
    match_scalars <;> field_simp <;> nlinarith
  rw [← he]
  exact hA hx hc (by linarith) ht (by ring)

/-- Under the cross-section equality, the positive child is the closed positive half of the hull. -/
lemma child_hull_eq_halfspace (X : Config n k) {S τ : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g)
    (hsec : convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | g y = 0} =
      convexHull ℝ (X '' (τ : Set (Fin n)))) :
    convexHull ℝ (X '' (childPts X S τ g : Set (Fin n))) =
      convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | 0 ≤ g y} := by
  classical
  let A := convexHull ℝ (X '' (childPts X S τ g : Set (Fin n)))
  let C := convexHull ℝ (X '' (S : Set (Fin n)))
  let B := convexHull ℝ (X '' (↑(S.filter fun a => g (X a) < 0) : Set (Fin n)))
  have hAC : A ⊆ C := labels_hull_mono X (childPts_subset X hw)
  have hBC : B ⊆ C := labels_hull_mono X (Finset.filter_subset _ _)
  have hcut : ∀ y ∈ C, g y = 0 → y ∈ A := by
    intro y hy hz
    exact labels_hull_mono X Finset.subset_union_right (hsec ▸ (show y ∈ C ∩ {y | g y = 0} from ⟨hy, hz⟩))
  apply Set.Subset.antisymm
  · exact fun y hy => ⟨hAC hy, child_hull_nonneg X hw y hy⟩
  rintro z ⟨hz, hzg⟩
  have hBn : ∀ y ∈ B, g y < 0 := by
    apply convexHull_min ?_ ((convex_Iio (0 : ℝ)).affine_preimage g)
    rintro _ ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2
  obtain ⟨p, hp, hpg⟩ := hw.2.2.2.1
  obtain ⟨q, hq, hqg⟩ := hw.2.2.2.2.1
  have hAne : A.Nonempty := ⟨X p, subset_convexHull ℝ _ ⟨p,
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hpg⟩), rfl⟩⟩
  have hBne : B.Nonempty := ⟨X q, subset_convexHull ℝ _ ⟨q,
    Finset.mem_filter.mpr ⟨hq, hqg⟩, rfl⟩⟩
  have hjoin : C ⊆ convexJoin ℝ A B := by
    apply convexHull_min ?_ ((convex_convexHull ℝ _).convexJoin (convex_convexHull ℝ _))
    rintro _ ⟨a, ha, rfl⟩
    rcases lt_trichotomy (g (X a)) 0 with hn | he | hp
    · exact subset_convexJoin_right hAne (subset_convexHull ℝ _ ⟨a, Finset.mem_filter.mpr ⟨ha, hn⟩, rfl⟩)
    · exact subset_convexJoin_left hBne (hcut _ (subset_convexHull ℝ _ ⟨a, ha, rfl⟩) he)
    · exact subset_convexJoin_left hBne (subset_convexHull ℝ _ ⟨a,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hp⟩), rfl⟩)
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_convexJoin.mp (hjoin hz)
  exact segment_clip_nonneg g (convex_convexHull ℝ _) (convex_convexHull ℝ _)
    hcut hx (hAC hx) (hBC hy) (child_hull_nonneg X hw x hx) (hBn y hy) hxy hzg

theorem section_iff_cover (X : Config n k) {S τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X S ∅ τ g) :
    convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | g y = 0} = convexHull ℝ (X '' (τ : Set (Fin n))) ↔
      convexHull ℝ (X '' (childPts X S τ g : Set (Fin n))) ∪
          convexHull ℝ (X '' (childPts X S τ (-g) : Set (Fin n))) =
        convexHull ℝ (X '' (S : Set (Fin n))) := by
  classical
  constructor
  · intro hsec
    have hn : convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | (-g) y = 0} =
        convexHull ℝ (X '' (τ : Set (Fin n))) := by simpa using hsec
    rw [child_hull_eq_halfspace X hw hsec,
      child_hull_eq_halfspace X (splitWitness_neg X hw) hn]
    ext y
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hy
      rcases le_total 0 (g y) with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, by change 0 ≤ -g y; linarith⟩
  · intro hcov
    apply Set.Subset.antisymm
    · rintro y ⟨hy, hz⟩
      have cut (f : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hwf : SplitWitness X S ∅ τ f)
          (hyf : y ∈ convexHull ℝ (X '' (childPts X S τ f : Set (Fin n)))) (hzf : f y = 0) :
          y ∈ convexHull ℝ (X '' (τ : Set (Fin n))) := by
        have hh := hull_zero_cut X (childPts X S τ f) f (fun a ha =>
          child_hull_nonneg X hwf _ (subset_convexHull ℝ _ ⟨a, ha, rfl⟩)) hyf hzf
        apply labels_hull_mono X ?_ hh
        intro a ha
        obtain ⟨ha, hz⟩ := Finset.mem_filter.mp ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact False.elim ((ne_of_gt (Finset.mem_filter.mp ha).2) hz)
        · exact ha
      rw [← hcov] at hy
      rcases hy with hy | hy
      · exact cut g hw hy hz
      · exact cut (-g) (splitWitness_neg X hw) hy (by simpa using hz)
    · intro y hy
      exact ⟨labels_hull_mono X hw.1 hy, hull_form_zero X τ g hw.2.2.1 y hy⟩
end Laminar
