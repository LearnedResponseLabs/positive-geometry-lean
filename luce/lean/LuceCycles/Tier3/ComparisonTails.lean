-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier3.Elementary
import LuceCycles.Tier3.AuxiliaryCycles
import LuceCycles.Tier3.Directional

open Equiv Equiv.Perm MeasureTheory
open scoped BigOperators

namespace LuceCycles.Tier3

private theorem comparisonRegion_mono {n : ℕ} (σ : Perm (Fin n)) {L M : ℕ} (h : L ≤ M) :
    comparisonRegion σ L ⊆ comparisonRegion σ M := by
  rintro i ⟨j, hj, hc⟩
  refine ⟨j, ?_, hc⟩
  change n / 2 - L < index j ∧ index j ≤ n - n / 2 + L at hj
  change n / 2 - M < index j ∧ index j ≤ n - n / 2 + M
  omega

private def depth {m : ℕ} (v : Coloured m) : ℕ := m - index (layer v)

private noncomputable def deepVertices {n : ℕ} (ρ : Perm (Fin n)) (L : ℕ) :
    Finset (Coloured (n / 2)) := by
  classical
  exact Finset.univ.filter fun v =>
    2 * L ≤ depth v ∧ colourLabel n v ∈ comparisonRegion ρ L

private theorem region_card_le {n : ℕ} (ρ : Perm (Fin n)) {M L : ℕ} (hM : M ≤ L) :
    (comparisonRegion ρ M).ncard ≤ 4 * L + 1 + (deepVertices ρ L).card := by
  classical
  let S := comparisonBand n (2 * L)
  let T : Set (Fin n) := colourLabel n '' (↑(deepVertices ρ L) : Set (Coloured (n / 2)))
  have hsub : comparisonRegion ρ M ⊆ S ∪ T := by
    intro v hv
    by_cases hs : v ∈ S
    · exact Or.inl hs
    · right
      obtain ⟨u, rfl⟩ := (auxiliaryLabels n).surjective v
      cases u with
      | inr j => exact (hs (middleLabel_mem_band j)).elim
      | inl u =>
        refine ⟨u, ?_, rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_, comparisonRegion_mono ρ hM hv⟩
        have h : ¬ n / 2 - (2 * L) < index (layer u) := fun h =>
          hs ((colourLabel_mem_band u).mpr h)
        have hi : 0 < index (layer u) := Nat.succ_pos _
        unfold depth
        omega
  have hT : T.ncard = (deepVertices ρ L).card := by
    dsimp only [T]
    rw [Set.ncard_image_of_injective _ (colourLabel_injective n), Set.ncard_coe_finset]
  have hS : S.ncard ≤ 4 * L + 1 := by
    have h := band_card_le n (2 * L)
    dsimp [S]
    omega
  exact (Set.ncard_le_ncard hsub).trans
    ((Set.ncard_union_le _ _).trans (add_le_add hS hT.le))

private theorem geometric_inverse_bound {b : ℝ} (hb : 0 < b) :
    (1 - Real.exp (-b))⁻¹ ≤ 1 + b⁻¹ := by
  have hpos : 0 < 1 - Real.exp (-b) := by
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  have h : Real.exp (-b) ≤ (1 + b)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp b)
  have he : (1 + b⁻¹)⁻¹ = 1 - (1 + b)⁻¹ := by
    field_simp
    ring
  calc
    _ ≤ ((1 + b⁻¹)⁻¹)⁻¹ := inv_anti₀ (by positivity) (by rw [he]; linarith)
    _ = _ := inv_inv _

private theorem deep_layer_sum {m L : ℕ} {b : ℝ} (hb : 0 < b) :
    (∑ j : Fin m, if 2 * L ≤ m - index j then
      Real.exp (-b * ((m - index j : ℕ) : ℝ)) else 0) ≤
      Real.exp (-b * (2 * L)) * (1 + b⁻¹) := by
  classical
  rw [← Finset.sum_filter]
  let S := (Finset.univ : Finset (Fin m)).filter (fun j => 2 * L ≤ m - index j)
  let f (j : Fin m) := m - index j - 2 * L
  have hMem : Set.MapsTo f (↑S : Set (Fin m)) (↑(Finset.range m) : Set ℕ) := by
    intro j _
    have hj := j.isLt
    simp only [Finset.coe_range, Set.mem_Iio, f, index]
    omega
  have hInj : Set.InjOn f (↑S : Set (Fin m)) := by
    intro i hi j hj he
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have h₁ := i.isLt
    have h₂ := j.isLt
    apply Fin.ext
    dsimp [f, index] at he hi' hj'
    omega
  have hEq (j : Fin m) (hj : j ∈ S) :
      Real.exp (-b * ((m - index j : ℕ) : ℝ)) =
        Real.exp (-b * (2 * L)) * Real.exp (-b) ^ f j := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    have hj' := (Finset.mem_filter.mp hj).2
    have hh : (m - index j : ℕ) = 2 * L + f j := by dsimp [f]; omega
    rw [hh]
    push_cast
    ring
  have hq : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)
  have hsum : (∑ i ∈ Finset.range m, Real.exp (-b) ^ i) ≤ 1 + b⁻¹ := by
    calc
      _ ≤ ∑' i : ℕ, Real.exp (-b) ^ i :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le hq).sum_le_tsum _
          (fun _ _ => by positivity)
      _ = (1 - Real.exp (-b))⁻¹ := tsum_geometric_of_lt_one (Real.exp_pos _).le hq
      _ ≤ _ := geometric_inverse_bound hb
  calc
    _ = ∑ j ∈ S, Real.exp (-b * (2 * L)) * Real.exp (-b) ^ f j :=
      Finset.sum_congr rfl hEq
    _ ≤ ∑ i ∈ Finset.range m, Real.exp (-b * (2 * L)) * Real.exp (-b) ^ i :=
      by
        have he : (∑ i ∈ S.image f, Real.exp (-b * (2 * L)) * Real.exp (-b) ^ i) =
            ∑ j ∈ S, Real.exp (-b * (2 * L)) * Real.exp (-b) ^ f j := Finset.sum_image hInj
        rw [← he]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hMem)
          (fun _ _ _ => by positivity)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)

private instance {m : ℕ} {d : ℝ} : IsProbabilityMeasure (twoCopies m d) := by
  unfold twoCopies
  infer_instance

private theorem deep_expected_bound {n : ℕ} {d a C : ℝ} (hw : 1 ≤ width d)
    (ha : 0 < a) (hC : 0 < C)
    (hdir : DirectionalBounds (twoCopies (n / 2) d) (fun uv => twoColour uv.1 uv.2)
      (index ∘ layer) (width d) a C) (L : ℕ) :
    (∫ ρ, ((deepVertices ρ L).card : ℝ) ∂auxiliaryLaw n d) ≤
      (2 * C * (1 + 2 / a)) * width d ^ 2 * Real.exp (-a * L / width d ^ 2) := by
  classical
  let w := width d
  let b := a / (2 * w ^ 2)
  let E (v : Coloured (n / 2)) : Set (Perm (Fin (n / 2)) × Perm (Fin (n / 2))) :=
    {uv | 2 * L ≤ depth v ∧ colourLabel n v ∈ comparisonRegion (auxiliaryPermutation uv.1 uv.2) L}
  have hw₂ : 1 ≤ w ^ 2 := by nlinarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hpoint (v : Coloured (n / 2)) :
      chance (twoCopies (n / 2) d) (E v) ≤
        C * (if 2 * L ≤ depth v then Real.exp (-b * depth v) else 0) := by
    split_ifs with hv
    · have hdir' := (hdir v (depth v - L)).1
      have hsub : E v ⊆ {uv | ∃ u ∈ markedCycle (twoColour uv.1 uv.2) v,
          index (layer v) + (depth v - L) ≤ index (layer u)} := by
        intro uv huv
        obtain ⟨u, hu, hl⟩ := (colourLabel_mem_region uv.1 uv.2 v).mp huv.2
        have hv' := (layer v).isLt
        dsimp [depth, index] at hv hl hv' ⊢
        exact ⟨u, hu, by omega⟩
      refine (Tier1.chance_mono _ hsub).trans (hdir'.trans ?_)
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
      have hh : (depth v : ℝ) ≤ 2 * ((depth v - L : ℕ) : ℝ) := by
        exact_mod_cast (show depth v ≤ 2 * (depth v - L) by omega)
      have hPos : 0 < w ^ 2 := by positivity
      change -a * ((depth v - L : ℕ) : ℝ) / w ^ 2 ≤ -b * depth v
      dsimp [b]
      apply (div_le_iff₀ hPos).mpr
      have he : -(a / (2 * w ^ 2)) * (depth v : ℝ) * w ^ 2 = -a * (depth v : ℝ) / 2 := by
        have hw₀ : w ≠ 0 := by positivity
        field_simp [hw₀]
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_left hh ha.le]
    · have hEmpty : E v = ∅ := by ext uv; simp [E, hv]
      simp [hEmpty, chance]
  have hIntegral :
      (∫ ρ, ((deepVertices ρ L).card : ℝ) ∂auxiliaryLaw n d) =
        ∑ v : Coloured (n / 2), chance (twoCopies (n / 2) d) (E v) := by
    unfold auxiliaryLaw
    rw [integral_map Measurable.of_discrete.aemeasurable
      (Measurable.of_discrete : Measurable (fun ρ : Perm (Fin n) => ((deepVertices ρ L).card : ℝ))).aestronglyMeasurable]
    simp_rw [← Tier1.integral_event (MeasurableSet.of_discrete : MeasurableSet (E _))]
    rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    congr 1
    ext uv
    simp only [deepVertices, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
      E, Set.indicator, Set.mem_setOf_eq]
    push_cast
    rfl
  have hBound : 1 + b⁻¹ ≤ (1 + 2 / a) * w ^ 2 := by
    have hbinv : b⁻¹ = (2 / a) * w ^ 2 := by dsimp [b]; field_simp
    rw [hbinv, add_mul, one_mul]
    linarith
  have hExp : -b * (2 * L) = -a * L / w ^ 2 := by dsimp [b]; ring
  rw [hIntegral]
  calc
    _ ≤ ∑ v : Coloured (n / 2), C * (if 2 * L ≤ depth v then Real.exp (-b * depth v) else 0) :=
      Finset.sum_le_sum fun v _ => hpoint v
    _ = 2 * C * (∑ j : Fin (n / 2), if 2 * L ≤ n / 2 - index j then
        Real.exp (-b * ((n / 2 - index j : ℕ) : ℝ)) else 0) := by
      rw [Fintype.sum_sum_type, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp [depth, layer]
      ring
    _ ≤ 2 * C * (Real.exp (-b * (2 * L)) * (1 + b⁻¹)) :=
      mul_le_mul_of_nonneg_left (deep_layer_sum hb) (by positivity)
    _ ≤ _ := by
      rw [hExp]
      calc
        _ ≤ 2 * C * (Real.exp (-a * L / w ^ 2) * ((1 + 2 / a) * w ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBound (by positivity)) (by positivity)
        _ = _ := by ring

private theorem width_tail_bound {n : ℕ}
    (μ : Measure (Perm (Fin n) × Perm (Fin n) × Fin (n / 2 + 1))) [IsProbabilityMeasure μ]
    {w c C C₀ x : ℝ} (hw : 1 ≤ w) (hc : 0 < c) (hC : 0 < C) (hx : 1 ≤ x)
    (hTail : ∀ t : ℝ, C₀ * w ≤ t → t < (n / 2 : ℕ) →
      chance μ {ω | t < (ω.2.2.val : ℝ)} ≤
        min 1 (C * w * Real.exp (-c * t / w) + C * Real.exp (-c * t)))
    {L : ℕ} (hL : x * w ^ 2 / 32 ≤ L) :
    chance μ {ω | L < ω.2.2.val} ≤
      (Real.exp ((c / 64) * (32 * C₀)) + C * ((c / 64)⁻¹ + 1)) * Real.exp (-(c / 64) * x) := by
  let b := c / 64
  have hb : 0 < b := by dsimp [b]; positivity
  have hw₂ : 1 ≤ w ^ 2 := by nlinarith
  by_cases hSmall : (L : ℝ) < C₀ * w
  · have hx' : x ≤ 32 * C₀ := by
      have hh := (mul_le_mul_of_nonneg_right hx (show 0 ≤ w - 1 by linarith))
      have hh' : x * w ≤ 32 * C₀ := by
        by_contra! h
        have hh'' := mul_lt_mul_of_pos_right h (show 0 < w by positivity)
        nlinarith [hL.trans_lt hSmall]
      nlinarith
    have he : 1 ≤ Real.exp (b * (32 * C₀)) * Real.exp (-b * x) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    exact (Tier1.chance_le_one _ _).trans (he.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
  · by_cases hmax : L < n / 2
    · have hT := (hTail L (le_of_not_gt hSmall) (by exact_mod_cast hmax)).trans (min_le_right _ _)
      have hExp₁ : b * w + -c * (L : ℝ) / w ≤ -b * x := by
        have hwx : w + x ≤ 2 * x * w := by
          nlinarith [mul_nonneg (show 0 ≤ x - 1 by linarith) (show 0 ≤ w - 1 by linarith)]
        have hCL : b * (2 * x * w ^ 2) ≤ c * (L : ℝ) := by
          dsimp [b]
          nlinarith [mul_le_mul_of_nonneg_left hL hc.le]
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwx
          (show 0 ≤ w by positivity)) hb.le
        have hCalc : b * w + -c * (L : ℝ) / w = (b * w ^ 2 - c * L) / w := by
          field_simp
          ring
        rw [hCalc]
        apply (div_le_iff₀ (show 0 < w by positivity)).mpr
        nlinarith
      have hExp₂ : -c * (L : ℝ) ≤ -b * x := by
        have h₁ := mul_le_mul_of_nonneg_left hL hc.le
        have h₂ := mul_le_mul_of_nonneg_left hw₂ (show 0 ≤ x by linarith)
        dsimp [b]
        nlinarith
      have ht : {ω : Perm (Fin n) × Perm (Fin n) × Fin (n / 2 + 1) | L < ω.2.2.val} =
          {ω | (L : ℝ) < (ω.2.2.val : ℝ)} := by ext ω; simp
      rw [ht]
      refine hT.trans ?_
      have hfirst : w * Real.exp (-c * (L : ℝ) / w) ≤ b⁻¹ * Real.exp (-b * x) := by
        calc
          _ ≤ (b⁻¹ * Real.exp (b * w)) * Real.exp (-c * (L : ℝ) / w) :=
            mul_le_mul_of_nonneg_right (Real.le_inv_mul_exp w hb) (by positivity)
          _ ≤ _ := by
            rw [mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp₁) (by positivity)
      calc
        _ ≤ C * (b⁻¹ + 1) * Real.exp (-b * x) := by
          have h₂ := Real.exp_le_exp.mpr hExp₂
          have ha := mul_le_mul_of_nonneg_left hfirst hC.le
          have hb' := mul_le_mul_of_nonneg_left h₂ hC.le
          linarith only [ha, hb', show
            C * w * Real.exp (-c * (L : ℝ) / w) =
              C * (w * Real.exp (-c * (L : ℝ) / w)) by ring,
            show C * (b⁻¹ + 1) * Real.exp (-b * x) =
              C * (b⁻¹ * Real.exp (-b * x)) + C * Real.exp (-b * x) by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    · have hEmpty : {ω : Perm (Fin n) × Perm (Fin n) × Fin (n / 2 + 1) | L < ω.2.2.val} = ∅ := by
        ext ω
        have hω := ω.2.2.isLt
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        omega
      rw [hEmpty]
      simp only [chance, measureReal_empty]
      positivity


private theorem width_sq_one_le {d : ℝ} (hd : slopeRange d) : 1 ≤ width d ^ 2 := by
  have h : 1 ≤ width d := by simpa only [width, inv_one] using inv_anti₀ hd.1 hd.2
  nlinarith

/-- The comparison-region tail, equation (Q-tail). -/
theorem comparison_region_tail {n : ℕ}
    (μ : Measure (Perm (Fin n) × Perm (Fin n) × Fin (n / 2 + 1))) [IsProbabilityMeasure μ]
    {d a A c C C₀ : ℝ} (hd : slopeRange d) (ha : 0 < a) (hA : 0 < A)
    (hc : 0 < c) (hC : 0 < C)
    (hdir : 2 ≤ n / 2 → DirectionalBounds (twoCopies (n / 2) d) (fun uv => twoColour uv.1 uv.2)
      (index ∘ layer) (width d) a A)
    (hAux : μ.map (fun ω => ω.2.1) = auxiliaryLaw n d)
    (hM : ∀ L : ℝ, C₀ * width d ≤ L → L < (n / 2 : ℕ) →
      chance μ {ω | L < (ω.2.2.val : ℝ)} ≤
        min 1 (C * width d * Real.exp (-c * L / width d) + C * Real.exp (-c * L)))
    (x : ℝ) (hx : 1 ≤ x) :
    let b := min (a / 32) (c / 64)
    let B := Real.exp (32 * b) +
      (Real.exp ((c / 64) * (32 * C₀)) + C * ((c / 64)⁻¹ + 1)) + 4 * A * (1 + 2 / a)
    chance μ {ω | x * width d ^ 2 < ((comparisonRegion ω.2.1 ω.2.2.val).ncard : ℝ)} ≤
      B * Real.exp (-b * x) := by
  let b := min (a / 32) (c / 64)
  let B₁ := Real.exp ((c / 64) * (32 * C₀)) + C * ((c / 64)⁻¹ + 1)
  let B₂ := 4 * A * (1 + 2 / a)
  let w := width d
  let y := x * w ^ 2
  let E := {ω : Perm (Fin n) × Perm (Fin n) × Fin (n / 2 + 1) |
    y < ((comparisonRegion ω.2.1 ω.2.2.val).ncard : ℝ)}
  have hb : 0 < b := by dsimp [b]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  have hw : 1 ≤ w := by simpa only [w, width, inv_one] using inv_anti₀ hd.1 hd.2
  have hw₂ : 1 ≤ w ^ 2 := width_sq_one_le hd
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hxy : x ≤ y := le_mul_of_one_le_right hx₀.le hw₂
  change chance μ E ≤ (Real.exp (32 * b) + B₁ + B₂) * Real.exp (-b * x)
  by_cases hy : 32 ≤ y
  · by_cases hn : 2 ≤ n / 2
    · let L := ⌊y / 16⌋₊
      have hL₀ : (L : ℝ) ≤ y / 16 := Nat.floor_le (by positivity)
      have hL₁ : y / 32 ≤ L := by
        have h := Nat.lt_floor_add_one (y / 16)
        change y / 16 < (L : ℝ) + 1 at h
        linarith
      let F := {ω : Perm (Fin n) × Perm (Fin n) × Fin (n / 2 + 1) | L < ω.2.2.val}
      let G := {ω : Perm (Fin n) × Perm (Fin n) × Fin (n / 2 + 1) |
        y / 2 < ((deepVertices ω.2.1 L).card : ℝ)}
      have hsub : E ⊆ F ∪ G := by
        intro ω hω
        by_cases hm : L < ω.2.2.val
        · exact Or.inl hm
        · right
          have hc := region_card_le ω.2.1 (le_of_not_gt hm)
          have hcast : ((comparisonRegion ω.2.1 ω.2.2.val).ncard : ℝ) ≤
              4 * (L : ℝ) + 1 + ((deepVertices ω.2.1 L).card : ℝ) := by exact_mod_cast hc
          change y < ((comparisonRegion ω.2.1 ω.2.2.val).ncard : ℝ) at hω
          change y / 2 < ((deepVertices ω.2.1 L).card : ℝ)
          linarith
      have hF : chance μ F ≤ B₁ * Real.exp (-(c / 64) * x) :=
        width_tail_bound μ hw hc hC hx hM hL₁
      have hG : chance μ G ≤ B₂ * Real.exp (-(a / 32) * x) := by
        have hmean : (∫ ω, ((deepVertices ω.2.1 L).card : ℝ) ∂μ) ≤
            (2 * A * (1 + 2 / a)) * w ^ 2 * Real.exp (-a * L / w ^ 2) := by
          have h := deep_expected_bound hw ha hA (hdir hn) L
          rw [← hAux, integral_map Measurable.of_discrete.aemeasurable
            (Measurable.of_discrete : Measurable
              (fun ρ : Perm (Fin n) => ((deepVertices ρ L).card : ℝ))).aestronglyMeasurable] at h
          exact h
        have he : -a * (L : ℝ) / w ^ 2 ≤ -(a / 32) * x := by
          apply (div_le_iff₀ (by positivity)).2
          dsimp [y] at hL₁
          nlinarith [mul_le_mul_of_nonneg_left hL₁ ha.le]
        calc
          _ ≤ (∫ ω, ((deepVertices ω.2.1 L).card : ℝ) ∂μ) / (y / 2) := by
            apply Tier1.chance_le_integral_div (by positivity)
              Integrable.of_finite (fun _ => Nat.cast_nonneg _)
            intro ω hω
            exact (show y / 2 < ((deepVertices ω.2.1 L).card : ℝ) from hω).le
          _ ≤ ((2 * A * (1 + 2 / a)) * w ^ 2 * Real.exp (-a * L / w ^ 2)) / (y / 2) :=
            div_le_div_of_nonneg_right hmean (by positivity)
          _ = (B₂ * Real.exp (-a * (L : ℝ) / w ^ 2)) / x := by
            dsimp [B₂, y]
            field_simp
            ring
          _ ≤ _ := by
            apply (div_le_iff₀ hx₀).mpr
            refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hB₂).trans ?_
            exact le_mul_of_one_le_right (by positivity) hx
      have hExp₁ : Real.exp (-(c / 64) * x) ≤ Real.exp (-b * x) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hx₀.le
      have hExp₂ : Real.exp (-(a / 32) * x) ≤ Real.exp (-b * x) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hx₀.le
      calc
        _ ≤ chance μ F + chance μ G := (Tier1.chance_mono _ hsub).trans (measureReal_union_le _ _)
        _ ≤ B₁ * Real.exp (-b * x) + B₂ * Real.exp (-b * x) :=
          add_le_add (hF.trans (mul_le_mul_of_nonneg_left hExp₁ hB₁))
            (hG.trans (mul_le_mul_of_nonneg_left hExp₂ hB₂))
        _ ≤ _ := by linarith only [show 0 ≤ Real.exp (32 * b) * Real.exp (-b * x) by positivity]
    · have hnR : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
      have hEmpty : E = ∅ := by
        ext ω
        simp only [E, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        have hcd : ((comparisonRegion ω.2.1 ω.2.2.val).ncard : ℝ) ≤ n := by
          exact_mod_cast (Set.ncard_le_card _).trans_eq (by simp : Nat.card (Fin n) = n)
        linarith
      rw [hEmpty]
      simp only [chance, measureReal_empty]
      positivity
  · have hExp : 1 ≤ Real.exp (32 * b) * Real.exp (-b * x) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [hxy.trans (le_of_not_ge hy)])
    calc
      _ ≤ 1 := Tier1.chance_le_one _ _
      _ ≤ _ := hExp.trans
        (mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_right hB₁).trans (le_add_of_nonneg_right hB₂)) (by positivity))

private theorem auxiliary_cycle_tail {n : ℕ} {d a A : ℝ}
    (hd : slopeRange d) (ha : 0 < a) (hA : 0 < A)
    (hDir : 2 ≤ n / 2 → DirectionalBounds (twoCopies (n / 2) d) (fun uv => twoColour uv.1 uv.2)
      (index ∘ layer) (width d) a A)
    (s : Fin n) (x : ℝ) (hx : 1 ≤ x) :
    chance (auxiliaryLaw n d) {ρ | x * width d ^ 2 < (cycleLength ρ s : ℝ)} ≤
      (max 1 (2 * A) * Real.exp a) * Real.exp (-(a / 4) * x) := by
  let μ := twoCopies (n / 2) d
  let f (uv : Perm (Fin (n / 2)) × Perm (Fin (n / 2))) := auxiliaryPermutation (n := n) uv.1 uv.2
  have hw : 1 ≤ width d := by simpa only [width, inv_one] using inv_anti₀ hd.1 hd.2
  have hxy : x ≤ x * width d ^ 2 := le_mul_of_one_le_right (by linarith) (width_sq_one_le hd)
  change chance (μ.map f) _ ≤ _
  rw [chance_map_discrete]
  by_cases hn : 2 ≤ n / 2
  · obtain ⟨v, rfl⟩ := (auxiliaryLabels n).surjective s
    cases v with
    | inl v =>
      change chance μ {uv | x * width d ^ 2 <
        (cycleLength (f uv) (colourLabel n v) : ℝ)} ≤ _
      simp only [f, auxLength_colourLabel]
      exact
        cycle_tail_of_directions colour (colour_layer_injective (n / 2)) hw ha hA (hDir hn) v x hx
    | inr v =>
      have hEmpty : f ⁻¹' {ρ | x * width d ^ 2 < (cycleLength ρ (middleLabel n v) : ℝ)} = ∅ := by
        ext uv
        simp only [Set.mem_preimage, Set.mem_setOf_eq, f, auxLength_middleLabel, Nat.cast_one,
          Set.mem_empty_iff_false, iff_false]
        exact not_lt_of_ge (hx.trans hxy)
      change chance μ (f ⁻¹' {ρ | x * width d ^ 2 < (cycleLength ρ (middleLabel n v) : ℝ)}) ≤ _
      rw [hEmpty]
      simp only [chance, measureReal_empty]
      positivity
  · by_cases hx₄ : x ≤ 4
    · have hExp : 1 ≤ Real.exp a * Real.exp (-(a / 4) * x) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc
        _ ≤ 1 := Tier1.chance_le_one _ _
        _ ≤ _ := hExp.trans (by
          rw [mul_assoc (max 1 (2 * A))]
          exact le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · have hEmpty : f ⁻¹' {ρ | x * width d ^ 2 < (cycleLength ρ s : ℝ)} = ∅ := by
        ext uv
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        have hsize : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
        have hcd : (cycleLength (f uv) s : ℝ) ≤ n := by
          exact_mod_cast (Finset.card_le_univ (markedCycle (f uv) s)).trans_eq (Fintype.card_fin n)
        linarith
      rw [hEmpty]
      simp only [chance, measureReal_empty]
      positivity

theorem tails_from_comparison (hDir : Statements.lem_directional)
    (hBounded : Statements.lem_bounded_tails) (hCompare : Statements.lem_comparison) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      (∀ (arr : Arrangement) (n : ℕ) (d : ℝ) (s : Fin n) (x : ℝ),
        0 < n → slopeRange d → 1 ≤ x →
        chance (permLaw n arr d) {σ | x * (d ^ 2)⁻¹ < (cycleLength σ s : ℝ)} ≤
          C * Real.exp (-a * x)) ∧
      ∀ (n : ℕ) (d x : ℝ), 0 < n → slopeRange d → 1 ≤ x →
        chance (permLaw n .fastLast d) {σ | x * (d ^ 2)⁻¹ < (oddPoints σ : ℝ)} ≤
          C * Real.exp (-a * x) := by
  obtain ⟨a, A, ha, hA, hD⟩ := directional_all_widths hDir hBounded
  obtain ⟨C₀, c, C, _, _, hc, hC, _, hComp⟩ := hCompare
  let b := min (a / 32) (c / 64)
  let B := Real.exp (32 * b) +
    (Real.exp ((c / 64) * (32 * C₀)) + C * ((c / 64)⁻¹ + 1)) + 4 * A * (1 + 2 / a)
  let D := max 1 (2 * A) * Real.exp a
  have hb : 0 < b := by dsimp [b]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hD' : 0 < D := by dsimp [D]; positivity
  have hb₁ : b ≤ a / 4 := (min_le_left _ _).trans (by linarith)
  have hSq (d : ℝ) : width d ^ 2 = (d ^ 2)⁻¹ := inv_pow d 2
  have hExp (x : ℝ) (hx : 1 ≤ x) : Real.exp (-(a / 4) * x) ≤ Real.exp (-b * x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb₁) (by linarith))
  have hLast (n : ℕ) (d x : ℝ) (hn : 2 ≤ n) (hd : slopeRange d) (hx : 1 ≤ x) :
      (∀ s : Fin n, chance (permLaw n .fastLast d)
        {σ | x * width d ^ 2 < (cycleLength σ s : ℝ)} ≤ (B + D) * Real.exp (-b * x)) ∧
      chance (permLaw n .fastLast d) {σ | x * width d ^ 2 < (oddPoints σ : ℝ)} ≤
        (B + D) * Real.exp (-b * x) := by
    obtain ⟨μ, hμ, hmap, hAux, _, hM, hRegion, _⟩ := hComp n d hn hd
    letI := hμ
    let y := x * width d ^ 2
    let Q := {ω : Perm (Fin n) × Perm (Fin n) × Fin (n / 2 + 1) |
      y < ((comparisonRegion ω.2.1 ω.2.2.val).ncard : ℝ)}
    have hQ : chance μ Q ≤ B * Real.exp (-b * x) :=
      comparison_region_tail μ hd ha hA hc hC (fun h => (hD (n / 2) d h hd).2) hAux hM x hx
    constructor
    · intro s
      let E : Set (Perm (Fin n)) := {ρ | y < (cycleLength ρ s : ℝ)}
      let F := (fun (ω : Perm (Fin n) × Perm (Fin n) × Fin (n / 2 + 1)) => ω.2.1) ⁻¹' E
      have hF : chance μ F ≤ D * Real.exp (-b * x) := by
        dsimp only [F]
        rw [← chance_map_discrete, hAux]
        exact (auxiliary_cycle_tail hd ha hA (fun h => (hD (n / 2) d h hd).2) s x hx).trans
          (mul_le_mul_of_nonneg_left (hExp x hx) hD'.le)
      change chance (permLaw n .fastLast d) E ≤ _
      rw [← hmap, chance_map_discrete]
      calc
        _ ≤ chance μ (Q ∪ F) := by
          apply chance_le_of_ae_imp
          filter_upwards [hRegion] with ω hω hcycle
          change y < (cycleLength ω.1 s : ℝ) at hcycle
          rcases hω.1 s with hsub | ⟨heq, _, _⟩
          · left
            refine hcycle.trans_le ?_
            exact_mod_cast (Set.ncard_le_ncard hsub : _)
          · right
            change y < (cycleLength ω.2.1 s : ℝ)
            simpa only [cycleLength, ← heq] using hcycle
        _ ≤ chance μ Q + chance μ F := measureReal_union_le _ _
        _ ≤ _ := by rw [add_mul]; exact add_le_add hQ hF
    · let E : Set (Perm (Fin n)) := {ρ | y < (oddPoints ρ : ℝ)}
      change chance (permLaw n .fastLast d) E ≤ _
      rw [← hmap, chance_map_discrete]
      calc
        _ ≤ chance μ Q := by
          apply chance_le_of_ae_imp
          filter_upwards [hRegion] with ω hω ho
          change y < (oddPoints ω.1 : ℝ) at ho
          refine ho.trans_le ?_
          exact_mod_cast oddPoints_le_region ω.1 _ hω.2
        _ ≤ _ := hQ.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD'.le) (by positivity))
  refine ⟨b, B + D, hb, add_pos hB hD', ?_, ?_⟩
  · intro arr n d s x hn hd hx
    rw [← hSq]
    by_cases hn₂ : 2 ≤ n
    · cases arr with
      | fastLast => exact (hLast n d x hn₂ hd hx).1 s
      | fastFirst =>
        have hw : 1 ≤ width d := by simpa only [width, inv_one] using inv_anti₀ hd.1 hd.2
        exact (cycle_tail_of_directions (fun _ => false) (first_colour_injective n) hw ha hA
          (hD n d hn₂ hd).1 s x hx).trans
          (mul_le_mul (le_add_of_nonneg_left hB.le) (hExp x hx) (by positivity) (by positivity))
    · have hSize : n = 1 := by omega
      have hEmpty : {σ : Perm (Fin n) | x * width d ^ 2 < (cycleLength σ s : ℝ)} = ∅ := by
        ext σ
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        have h := (Finset.card_le_univ (markedCycle σ s)).trans_eq
          ((Fintype.card_fin n).trans hSize)
        have h' : (cycleLength σ s : ℝ) ≤ 1 := by exact_mod_cast h
        exact not_lt_of_ge (h'.trans (hx.trans (le_mul_of_one_le_right (by linarith) (width_sq_one_le hd))))
      rw [hEmpty]
      simp only [chance, measureReal_empty]
      positivity
  · intro n d x hn hd hx
    rw [← hSq]
    by_cases hn₂ : 2 ≤ n
    · exact (hLast n d x hn₂ hd hx).2
    · have hSize : n = 1 := by omega
      have hEmpty : {σ : Perm (Fin n) | x * width d ^ 2 < (oddPoints σ : ℝ)} = ∅ := by
        ext σ
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        have h := (Finset.card_le_univ (Finset.univ.filter fun s : Fin n =>
          cycleLength σ s % 2 = 1)).trans_eq ((Fintype.card_fin n).trans hSize)
        have h' : (oddPoints σ : ℝ) ≤ 1 := by exact_mod_cast h
        exact not_lt_of_ge (h'.trans (hx.trans (le_mul_of_one_le_right (by linarith) (width_sq_one_le hd))))
      rw [hEmpty]
      simp only [chance, measureReal_empty]
      positivity

theorem tail_from_directional : Statements.lem_directional → Statements.lem_bounded_tails →
    Statements.lem_comparison → Statements.thm_tail := by
  intro hDir hBounded hCompare
  obtain ⟨a, C, ha, hC, hTail, _⟩ := tails_from_comparison hDir hBounded hCompare
  exact ⟨a, C, ha, hC, hTail⟩

end LuceCycles.Tier3
