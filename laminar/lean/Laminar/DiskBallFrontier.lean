/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallSides
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Laminar, layer 6 (batch 3): the frontier of a parabola polygon

For the hull `P` of finitely many points of the parabola: every point of a side lies in the frontier of `P`, and every
point of the frontier lies on a side (a side with a chord through it). -/

noncomputable section
namespace Laminar

open Filter Topology

/-- A point where an affine function of non-trivial slope vanishes is not interior to the set where it is nonnegative. -/
lemma not_mem_interior_of_chordL {P : Set Pl} {A B : ℝ} (hAB : A ≠ B) (hP : ∀ z ∈ P, 0 ≤ chordL A B z)
    {w : Pl} (hw : chordL A B w = 0) : w ∉ interior P := by
  intro hint
  set e : Pl := mk2 0 (-(B - A)) with he
  have hcont : Continuous fun ε : ℝ => w + ε • e := by fun_prop
  have hmem : ∀ᶠ ε in 𝓝 (0 : ℝ), w + ε • e ∈ P := by
    have : P ∈ 𝓝 ((fun ε : ℝ => w + ε • e) 0) := by
      simp only [zero_smul, add_zero]
      exact mem_interior_iff_mem_nhds.mp hint
    exact hcont.continuousAt.eventually_mem this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hmem
  have hε : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have hin := hP _ (hball hε)
  have hne : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have : chordL A B (w + (δ / 2) • e) = -(δ / 2) * (B - A) ^ 2 := by
    simp only [chordL, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he, mk2_zero, mk2_one] at hw ⊢
    nlinarith [hw]
  rw [this] at hin
  have : 0 < (δ / 2) * (B - A) ^ 2 := by positivity
  linarith

lemma hull_chordL_nonneg {V : Set ℝ} {A B : ℝ} (h : IsSide V A B) :
    ∀ z ∈ convexHull ℝ (parab '' V), 0 ≤ chordL A B z := by
  intro z hz
  have := convexHull_min (s := parab '' V) (t := {z : Pl | 0 ≤ chordL A B z})
    (by rintro _ ⟨v, hv, rfl⟩; simpa using h.left_nonneg v hv) (convex_chordL_nonneg A B) hz
  exact this

lemma segment_subset_hull {V : Set ℝ} {A B : ℝ} (hA : A ∈ V) (hB : B ∈ V) :
    segment ℝ (parab A) (parab B) ⊆ convexHull ℝ (parab '' V) :=
  (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ⟨A, hA, rfl⟩) (subset_convexHull ℝ _ ⟨B, hB, rfl⟩)

lemma chordL_segment {A B : ℝ} {w : Pl} (hw : w ∈ segment ℝ (parab A) (parab B)) : chordL A B w = 0 := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hw
  rw [chordL_comb A B _ _ hab]
  simp [omg]

/-- **A side lies in the frontier.** -/
theorem side_subset_frontier {V : Set ℝ} {A B : ℝ} (h : IsSide V A B) :
    segment ℝ (parab A) (parab B) ⊆ frontier (convexHull ℝ (parab '' V)) := by
  intro w hw
  have hwP : w ∈ convexHull ℝ (parab '' V) := segment_subset_hull h.1 h.2.1 hw
  refine ⟨subset_closure hwP, ?_⟩
  exact not_mem_interior_of_chordL h.2.2.1 (hull_chordL_nonneg h) (chordL_segment hw)

lemma pl_functional (f : Pl →L[ℝ] ℝ) (y : Pl) : f y = y 0 * f (mk2 1 0) + y 1 * f (mk2 0 1) := by
  have : y = (y 0) • mk2 1 0 + (y 1) • mk2 0 1 := by
    apply pl_ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma side_of_support {V : Set ℝ} {t₁ t₂ β : ℝ} (hlt : t₁ < t₂) (hβ : β ≠ 0)
    (hle : ∀ v ∈ V, β * ((v - t₁) * (v - t₂)) ≤ 0) (h1 : t₁ ∈ V) (h2 : t₂ ∈ V) :
    IsSide V t₁ t₂ ∨ IsSide V t₂ t₁ := by
  have hd : 0 < t₂ - t₁ := sub_pos.mpr hlt
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · left
    refine ⟨h1, h2, hlt.ne, ?_⟩
    intro v hv hv1 hv2
    have h := hle v hv
    have hq : 0 ≤ (v - t₁) * (v - t₂) := by nlinarith
    have hq0 : (v - t₁) * (v - t₂) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hv1) (sub_ne_zero.mpr hv2)
    unfold omg
    have : 0 < (v - t₁) * (v - t₂) := lt_of_le_of_ne hq (Ne.symm hq0)
    nlinarith
  · right
    refine ⟨h2, h1, hlt.ne', ?_⟩
    intro v hv hv2 hv1
    have h := hle v hv
    have hq : (v - t₁) * (v - t₂) ≤ 0 := by nlinarith
    have hq0 : (v - t₁) * (v - t₂) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hv1) (sub_ne_zero.mpr hv2)
    unfold omg
    have : (v - t₁) * (v - t₂) < 0 := lt_of_le_of_ne hq hq0
    nlinarith

/-- **A frontier point lies on a side.** -/
theorem frontier_subset_sides {V : Set ℝ} (hV : V.Finite)
    (hint : (interior (convexHull ℝ (parab '' V))).Nonempty)
    (hvert : ∀ t ∈ V, ∃ t', IsSide V t t' ∨ IsSide V t' t) :
    ∀ z ∈ frontier (convexHull ℝ (parab '' V)),
      ∃ t t', IsSide V t t' ∧ z ∈ segment ℝ (parab t) (parab t') := by
  classical
  set P := convexHull ℝ (parab '' V) with hPdef
  have hPc : IsCompact P := (hV.image parab).isCompact_convexHull ℝ
  have hPcl : IsClosed P := hPc.isClosed
  have hPconv : Convex ℝ P := convex_convexHull ℝ _
  intro z hz
  have hzP : z ∈ P := hPcl.frontier_subset hz
  have hzI : z ∉ interior P := hz.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hPconv.interior isOpen_interior hzI
  have hfP : ∀ y ∈ P, f y ≤ f z := by
    intro y hy
    have h1 : P ⊆ closure (interior P) := by
      rw [hPconv.closure_interior_eq_closure_of_nonempty_interior hint]; exact subset_closure
    have h2 : closure (interior P) ⊆ {y | f y ≤ f z} :=
      closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
    exact h2 (h1 hy)
  set α := f (mk2 1 0) with hα
  set β := f (mk2 0 1) with hβ
  have hfy : ∀ y : Pl, f y = y 0 * α + y 1 * β := fun y => pl_functional f y
  have hnz : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hh
    push Not at hh
    obtain ⟨a, ha⟩ := hint
    have := hf a ha
    rw [hfy a, hfy z, hh.1, hh.2] at this
    simp at this
  -- the weights
  obtain ⟨S, hS⟩ : ∃ S : Finset Pl, (S : Set Pl) = parab '' V :=
    ⟨(hV.image parab).toFinset, Set.Finite.coe_toFinset _⟩
  have hzS : z ∈ convexHull ℝ (S : Set Pl) := by rw [hS]; exact hzP
  obtain ⟨w, hw0, hw1, hwz⟩ := Finset.mem_convexHull'.mp hzS
  have hSmem : ∀ y ∈ S, ∃ t ∈ V, y = parab t := by
    intro y hy
    have : y ∈ (S : Set Pl) := hy
    rw [hS] at this
    obtain ⟨t, ht, rfl⟩ := this
    exact ⟨t, ht, rfl⟩
  have hSP : ∀ y ∈ S, y ∈ P := by
    intro y hy
    have : y ∈ (S : Set Pl) := hy
    rw [hS] at this
    exact subset_convexHull ℝ _ this
  have hfz : f z = ∑ y ∈ S, w y * f y := by
    rw [← hwz, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hzero : ∀ y ∈ S, w y * (f z - f y) = 0 := by
    have hsum : ∑ y ∈ S, w y * (f z - f y) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, ← hfz]
      ring
    have hnn : ∀ y ∈ S, 0 ≤ w y * (f z - f y) := fun y hy =>
      mul_nonneg (hw0 y hy) (sub_nonneg.mpr (hfP y (hSP y hy)))
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
  have hsupp : ∀ y ∈ S, 0 < w y → f y = f z := by
    intro y hy hpos
    have := hzero y hy
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  -- a point in the support
  have hex : ∃ y₁ ∈ S, 0 < w y₁ := by
    by_contra hh
    push Not at hh
    have : ∑ y ∈ S, w y = 0 :=
      Finset.sum_eq_zero fun y hy => le_antisymm (hh y hy) (hw0 y hy)
    linarith
  obtain ⟨y₁, hy₁S, hy₁w⟩ := hex
  obtain ⟨t₁, ht₁V, rfl⟩ := hSmem y₁ hy₁S
  have hsupp_zero : ∀ T : Finset Pl, T ⊆ S → (∀ y ∈ S, 0 < w y → y ∈ T) → ∀ y ∈ S, y ∉ T → w y = 0 := by
    intro T _ hT y hy hyn
    by_contra hne
    exact hyn (hT y hy (lt_of_le_of_ne (hw0 y hy) (Ne.symm hne)))
  by_cases hone : ∀ y ∈ S, 0 < w y → y = parab t₁
  · -- a vertex
    have hT : ({parab t₁} : Finset Pl) ⊆ S := by simpa using hy₁S
    have hz0 := hsupp_zero {parab t₁} hT (fun y hy hp => by simpa using hone y hy hp)
    have hsub : ∑ y ∈ ({parab t₁} : Finset Pl), w y • y = ∑ y ∈ S, w y • y :=
      Finset.sum_subset hT (fun y hy hyn => by simp [hz0 y hy hyn])
    have hsub1 : ∑ y ∈ ({parab t₁} : Finset Pl), w y = ∑ y ∈ S, w y :=
      Finset.sum_subset hT (fun y hy hyn => by simp [hz0 y hy hyn])
    rw [Finset.sum_singleton] at hsub hsub1
    have hw1' : w (parab t₁) = 1 := by rw [hsub1]; exact hw1
    have hz1 : z = parab t₁ := by rw [← hwz, ← hsub, hw1', one_smul]
    obtain ⟨t', ht'⟩ := hvert t₁ ht₁V
    rcases ht' with h | h
    · exact ⟨t₁, t', h, hz1 ▸ left_mem_segment ℝ _ _⟩
    · exact ⟨t', t₁, h, hz1 ▸ right_mem_segment ℝ _ _⟩
  · push Not at hone
    obtain ⟨y₂, hy₂S, hy₂w, hy₂n⟩ := hone
    obtain ⟨t₂, ht₂V, rfl⟩ := hSmem y₂ hy₂S
    have ht12 : t₁ ≠ t₂ := fun h => hy₂n (by rw [h])
    have hκ₁ : f (parab t₁) = f z := hsupp _ hy₁S hy₁w
    have hκ₂ : f (parab t₂) = f z := hsupp _ hy₂S hy₂w
    have hft : ∀ t : ℝ, f (parab t) = t * α + t ^ 2 * β := fun t => by rw [hfy]; simp
    have hdiff : (t₁ - t₂) * (α + (t₁ + t₂) * β) = 0 := by
      have := hκ₁.trans hκ₂.symm
      rw [hft, hft] at this
      linear_combination this
    have hα' : α = -((t₁ + t₂) * β) := by
      rcases mul_eq_zero.mp hdiff with h | h
      · exact absurd (sub_eq_zero.mp h) ht12
      · linarith
    have hβ0 : β ≠ 0 := by
      intro h0
      rcases hnz with h | h
      · exact h (by rw [hα', h0]; ring)
      · exact h h0
    have hκ : f z = t₁ * t₂ * (-β) := by
      rw [← hκ₁, hft, hα']; ring
    have hgen : ∀ t : ℝ, f (parab t) - f z = β * ((t - t₁) * (t - t₂)) := by
      intro t; rw [hft, hκ, hα']; ring
    have hle : ∀ v ∈ V, β * ((v - t₁) * (v - t₂)) ≤ 0 := by
      intro v hv
      have := hfP (parab v) (subset_convexHull ℝ _ ⟨v, hv, rfl⟩)
      linarith [hgen v]
    have hside : IsSide V t₁ t₂ ∨ IsSide V t₂ t₁ := by
      rcases lt_or_gt_of_ne ht12 with hlt | hgt
      · exact side_of_support hlt hβ0 hle ht₁V ht₂V
      · have := side_of_support hgt hβ0 (fun v hv => by rw [mul_comm (v - t₂)]; exact hle v hv) ht₂V ht₁V
        exact this.symm
    -- every support point is one of the two
    have hroot : ∀ y ∈ S, 0 < w y → y = parab t₁ ∨ y = parab t₂ := by
      intro y hy hp
      obtain ⟨t₃, ht₃V, rfl⟩ := hSmem y hy
      have := hgen t₃
      rw [hsupp _ hy hp, sub_self] at this
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd h hβ0
      · rcases mul_eq_zero.mp h with h | h
        · left; rw [sub_eq_zero.mp h]
        · right; rw [sub_eq_zero.mp h]
    have hT : ({parab t₁, parab t₂} : Finset Pl) ⊆ S := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have hz0 := hsupp_zero {parab t₁, parab t₂} hT (fun y hy hp => by simpa using hroot y hy hp)
    have hne : parab t₁ ≠ parab t₂ := fun h => ht12 (by simpa using congrArg (fun z : Pl => z 0) h)
    have hsub : ∑ y ∈ ({parab t₁, parab t₂} : Finset Pl), w y • y = ∑ y ∈ S, w y • y :=
      Finset.sum_subset hT (fun y hy hyn => by simp [hz0 y hy hyn])
    have hsub1 : ∑ y ∈ ({parab t₁, parab t₂} : Finset Pl), w y = ∑ y ∈ S, w y :=
      Finset.sum_subset hT (fun y hy hyn => by simp [hz0 y hy hyn])
    rw [Finset.sum_pair hne] at hsub hsub1
    have hseg : z ∈ segment ℝ (parab t₁) (parab t₂) :=
      ⟨w (parab t₁), w (parab t₂), hw0 _ hy₁S, hw0 _ hy₂S, by rw [hsub1]; exact hw1, by rw [← hwz, ← hsub]⟩
    rcases hside with h | h
    · exact ⟨t₁, t₂, h, hseg⟩
    · exact ⟨t₂, t₁, h, by rwa [segment_symm]⟩

lemma parab_affineIndependent {t₁ t₂ t₃ : ℝ} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    AffineIndependent ℝ ![parab t₁, parab t₂, parab t₃] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
  have hv' : w 0 • parab t₁ + w 1 • parab t₂ + w 2 • parab t₃ = 0 := by
    simpa [Fin.sum_univ_three] using hv
  have hw' : w 0 + w 1 + w 2 = 0 := by simpa [Fin.sum_univ_three] using hw
  clear hv hw
  have e0 := congrArg (fun z : Pl => z 0) hv'
  have e1 := congrArg (fun z : Pl => z 1) hv'
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, parab_zero, parab_one, PiLp.zero_apply] at e0 e1
  obtain ⟨d1, d2, d3⟩ := par3_indep h12 h13 h23 (d₁ := w 0) (d₂ := w 1) (d₃ := w 2) hw'
    (by linear_combination e0) (by linear_combination e1)
  intro i; fin_cases i <;> simpa

/-- The hull of the parabola points at three distinct parameters has interior points. -/
lemma hull_interior_nonempty {V : Set ℝ} {t₁ t₂ t₃ : ℝ} (h1 : t₁ ∈ V) (h2 : t₂ ∈ V) (h3 : t₃ ∈ V)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    (interior (convexHull ℝ (parab '' V))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  have hI := parab_affineIndependent h12 h13 h23
  have hspan : affineSpan ℝ (Set.range ![parab t₁, parab t₂, parab t₃]) = ⊤ := by
    apply hI.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    simp
  apply top_unique
  rw [← hspan]
  apply affineSpan_mono
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨t₁, h1, rfl⟩
  · exact ⟨t₂, h2, rfl⟩
  · exact ⟨t₃, h3, rfl⟩

end Laminar
