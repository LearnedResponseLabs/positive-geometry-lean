/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CornerPlanar

/-! # Laminar, layer 6 (batch 4): the vector model of `prop:corner`

Fix a plane `N`, a direction `d` in it, and vectors `y z` seen from a point of the edge, all on one side of `N`.
A linear form `L` with `L d > 0` and sign `sg z` at every `y z` exists iff no straddling triple (in the order of the
angle around `d`) has its middle vector on the wrong side of the plane of the outer two. -/

noncomputable section

namespace Laminar

/-- The determinant of the rows `(a₁, a₂, a₃)`, `(b₁, b₂, b₃)`, `(c₁, c₂, c₃)`. -/
def detR (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : ℝ :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

/-- The determinant of three vectors of `ℝ³` (the rows). -/
def det3 (p q r : Fin 3 → ℝ) : ℝ := detR (p 0) (p 1) (p 2) (q 0) (q 1) (q 2) (r 0) (r 1) (r 2)

/-- The dot product of two vectors of `ℝ³`. -/
def dot3 (p q : Fin 3 → ℝ) : ℝ := p 0 * q 0 + p 1 * q 1 + p 2 * q 2

/-- The cross product of two vectors of `ℝ³`. -/
def cross3 (p q : Fin 3 → ℝ) : Fin 3 → ℝ := fun i =>
  if i = 0 then p 1 * q 2 - p 2 * q 1 else if i = 1 then p 2 * q 0 - p 0 * q 2 else p 0 * q 1 - p 1 * q 0

lemma dot3_cross3 (p q r : Fin 3 → ℝ) : dot3 (cross3 p q) r = det3 p q r := by
  simp only [dot3, cross3, det3, detR]
  simp
  ring

lemma model_I1 (N d p q : Fin 3 → ℝ) :
    dot3 N p * det3 d N q - det3 d N p * dot3 N q = dot3 N N * det3 d p q - dot3 N d * det3 N p q := by
  simp only [dot3, det3, detR]
  ring

lemma model_I2 (N d p q r : Fin 3 → ℝ) :
    detR (dot3 N p) (dot3 d p) (det3 d N p) (dot3 N q) (dot3 d q) (det3 d N q)
        (dot3 N r) (dot3 d r) (det3 d N r) =
      (dot3 N d ^ 2 - dot3 N N * dot3 d d) * det3 p q r := by
  simp only [dot3, det3, detR]
  ring

lemma model_dep (L d yi yj yk : Fin 3 → ℝ) :
    det3 d yj yk * dot3 L yi - det3 yi yk d * dot3 L yj + det3 d yi yj * dot3 L yk +
      det3 yi yk yj * dot3 L d = 0 := by
  simp only [dot3, det3, detR]
  ring

lemma model_E_d (N d : Fin 3 → ℝ) : det3 d N d = 0 := by
  simp only [det3, detR]
  ring

variable {ι : Type*}

/-- Positivity of the transverse determinant of a straddling pair of angular steps. -/
lemma model_Dd_pos {N d yi yj yk : Fin 3 → ℝ} (hNd : dot3 N d = 0) (hi : 0 < dot3 N yi) (hj : 0 < dot3 N yj)
    (hk : 0 < dot3 N yk) (hij : 0 < det3 d yi yj) (hjk : 0 < det3 d yj yk) : 0 < det3 yi yk d := by
  have h := model_dep N d yi yj yk
  rw [hNd] at h
  have : det3 yi yk d * dot3 N yj = det3 d yj yk * dot3 N yi + det3 d yi yj * dot3 N yk := by linarith
  have hp : 0 < det3 d yj yk * dot3 N yi + det3 d yi yj * dot3 N yk := by positivity
  rw [← this] at hp
  exact (mul_pos_iff_of_pos_right hj).mp hp

/-- **Necessity.** A form `L` with `L d > 0` and the signs `sg` puts the middle of a straddling triple on the
correct side of the plane of the outer two. -/
lemma model_necessity {N d L yi yj yk : Fin 3 → ℝ} {si sj sk : ℝ} (hNd : dot3 N d = 0)
    (hi : 0 < dot3 N yi) (hj : 0 < dot3 N yj) (hk : 0 < dot3 N yk)
    (hij : 0 < det3 d yi yj) (hjk : 0 < det3 d yj yk) (hLd : 0 < dot3 L d)
    (hsi : si = 1 ∨ si = -1) (hLi : 0 < si * dot3 L yi) (hLj : 0 < sj * dot3 L yj) (hLk : 0 < sk * dot3 L yk)
    (hik : si = sk) (hj' : sj = -si) : 0 < sj * det3 yi yk yj := by
  have hDd := model_Dd_pos hNd hi hj hk hij hjk
  have h := model_dep L d yi yj yk
  rcases hsi with rfl | rfl
  · subst hik
    subst hj'
    have hLi' : 0 < dot3 L yi := by linarith
    have hLk' : 0 < dot3 L yk := by linarith
    have hLj' : dot3 L yj < 0 := by linarith
    have a : 0 < det3 d yj yk * dot3 L yi + det3 d yi yj * dot3 L yk := by positivity
    have b : det3 yi yk d * dot3 L yj < 0 := mul_neg_of_pos_of_neg hDd hLj'
    have c : det3 yi yk yj * dot3 L d < 0 := by linarith
    have hD : det3 yi yk yj < 0 := by
      by_contra hcon
      exact absurd c (not_lt.mpr (mul_nonneg (not_lt.mp hcon) hLd.le))
    linarith
  · subst hik
    subst hj'
    have hLi' : dot3 L yi < 0 := by linarith
    have hLk' : dot3 L yk < 0 := by linarith
    have hLj' : 0 < dot3 L yj := by linarith
    have a : det3 d yj yk * dot3 L yi + det3 d yi yj * dot3 L yk < 0 := by
      have := mul_neg_of_pos_of_neg hjk hLi'
      have := mul_neg_of_pos_of_neg hij hLk'
      linarith
    have b : 0 < det3 yi yk d * dot3 L yj := mul_pos hDd hLj'
    have c : 0 < det3 yi yk yj * dot3 L d := by linarith
    have hD : 0 < det3 yi yk yj := (mul_pos_iff_of_pos_right hLd).mp c
    linarith

lemma dot3_form (N d : Fin 3 → ℝ) (μ l : ℝ) (v : Fin 3 → ℝ) :
    dot3 (fun m => l * N m + d m + μ * cross3 d N m) v =
      l * dot3 N v + dot3 d v + μ * det3 d N v := by
  rw [← dot3_cross3]
  simp only [dot3]
  ring

lemma dot3_self_pos_of {N y : Fin 3 → ℝ} (h : 0 < dot3 N y) : 0 < dot3 N N := by
  by_contra hcon
  have h0 : N 0 = 0 ∧ N 1 = 0 ∧ N 2 = 0 := by
    simp only [dot3] at hcon
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (N 0), sq_nonneg (N 1), sq_nonneg (N 2)]
  simp only [dot3, h0.1, h0.2.1, h0.2.2] at h
  linarith

/-- **The vector model of `prop:corner`.** -/
theorem corner_model (s : Finset ι) (y : ι → Fin 3 → ℝ) (sg : ι → ℝ) (N d : Fin 3 → ℝ)
    (hsg : ∀ z ∈ s, sg z = 1 ∨ sg z = -1) (hNd : dot3 N d = 0) (hdd : 0 < dot3 d d)
    (hγ : ∀ z ∈ s, 0 < dot3 N (y z))
    (hne : ∀ z ∈ s, ∀ w ∈ s, z ≠ w → det3 d (y z) (y w) ≠ 0) :
    (∃ L : Fin 3 → ℝ, 0 < dot3 L d ∧ ∀ z ∈ s, 0 < sg z * dot3 L (y z)) ↔
    (∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, 0 < det3 d (y i) (y j) → 0 < det3 d (y j) (y k) → sg i = sg k →
        sg j = -sg i → 0 < sg j * det3 (y i) (y k) (y j)) := by
  constructor
  · rintro ⟨L, hLd, hL⟩ i hi j hj k hk hij hjk hik hj'
    exact model_necessity hNd (hγ i hi) (hγ j hj) (hγ k hk) hij hjk hLd (hsg i hi) (hL i hi) (hL j hj)
      (hL k hk) hik hj'
  · intro H
    rcases s.eq_empty_or_nonempty with rfl | ⟨z0, hz0⟩
    · exact ⟨d, hdd, by simp⟩
    have hNN : 0 < dot3 N N := dot3_self_pos_of (hγ z0 hz0)
    set γ : ι → ℝ := fun z => dot3 N (y z) with hγd
    set A : ι → ℝ := fun z => dot3 d (y z) with hAd
    set B : ι → ℝ := fun z => det3 d N (y z) with hBd
    set a : ι → ℝ := fun z => A z / γ z with had
    set b : ι → ℝ := fun z => B z / γ z with hbd
    have hγne : ∀ z ∈ s, γ z ≠ 0 := fun z hz => (hγ z hz).ne'
    -- the order of the abscissae is the order of the angle
    have hI1 : ∀ z w, γ z * B w - B z * γ w = dot3 N N * det3 d (y z) (y w) := by
      intro z w
      have := model_I1 N d (y z) (y w)
      rw [hNd, zero_mul, sub_zero] at this
      exact this
    have hbinj : ∀ z ∈ s, ∀ w ∈ s, b z = b w → z = w := by
      intro z hz w hw hzw
      by_contra hne'
      have h1 := hne z hz w hw hne'
      have h2 : B z * γ w = B w * γ z := by
        simp only [hbd] at hzw
        field_simp [hγne z hz, hγne w hw] at hzw
        linarith
      have := hI1 z w
      have h3 : dot3 N N * det3 d (y z) (y w) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h | h
      · exact hNN.ne' h
      · exact h1 h
    have hang : ∀ z ∈ s, ∀ w ∈ s, b z < b w → 0 < det3 d (y z) (y w) := by
      intro z hz w hw hlt
      have hzw : B z * γ w < B w * γ z := by
        simp only [hbd] at hlt
        rw [div_lt_div_iff₀ (hγ z hz) (hγ w hw)] at hlt
        linarith
      have := hI1 z w
      have h3 : 0 < dot3 N N * det3 d (y z) (y w) := by linarith
      exact (mul_pos_iff_of_pos_left hNN).mp h3
    have hH : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, b i < b j → b j < b k → sg i = sg k → sg j = -sg i →
        0 < sg j * ((a j - a i) * (b k - b i) - (a k - a i) * (b j - b i)) := by
      intro i hi j hj k hk hbij hbjk hik hj'
      have hD := H i hi j hj k hk (hang i hi j hj hbij) (hang j hj k hk hbjk) hik hj'
      have e1 : γ i * γ k * γ j * ((a j - a i) * (b k - b i) - (a k - a i) * (b j - b i)) =
          - detR (γ i) (A i) (B i) (γ k) (A k) (B k) (γ j) (A j) (B j) := by
        simp only [had, hbd, detR]
        field_simp [hγne i hi, hγne j hj, hγne k hk]
        ring
      have e2 := model_I2 N d (y i) (y k) (y j)
      rw [hNd] at e2
      have e3 : γ i * γ k * γ j * ((a j - a i) * (b k - b i) - (a k - a i) * (b j - b i)) =
          dot3 N N * dot3 d d * det3 (y i) (y k) (y j) := by
        rw [e1]
        have : detR (γ i) (A i) (B i) (γ k) (A k) (B k) (γ j) (A j) (B j) =
            (0 ^ 2 - dot3 N N * dot3 d d) * det3 (y i) (y k) (y j) := e2
        rw [this]; ring
      have hpos : 0 < γ i * γ k * γ j := by
        have := hγ i hi; have := hγ k hk; have := hγ j hj
        positivity
      have h4 : 0 < (γ i * γ k * γ j) * (sg j * ((a j - a i) * (b k - b i) - (a k - a i) * (b j - b i))) := by
        have : (γ i * γ k * γ j) * (sg j * ((a j - a i) * (b k - b i) - (a k - a i) * (b j - b i))) =
            dot3 N N * dot3 d d * (sg j * det3 (y i) (y k) (y j)) := by
          calc _ = sg j * (γ i * γ k * γ j * ((a j - a i) * (b k - b i) - (a k - a i) * (b j - b i))) := by ring
            _ = _ := by rw [e3]; ring
        rw [this]; positivity
      exact (mul_pos_iff_of_pos_left hpos).mp h4
    obtain ⟨μ, l, hμ⟩ := planar_separation s a b sg hsg hbinj hH
    refine ⟨fun m => l * N m + d m + μ * cross3 d N m, ?_, ?_⟩
    · rw [dot3_form, hNd, model_E_d]; linarith
    · intro z hz
      rw [dot3_form]
      have := hμ z hz
      have hz' : 0 < γ z := hγ z hz
      have e : sg z * (l * dot3 N (y z) + dot3 d (y z) + μ * det3 d N (y z)) =
          γ z * (sg z * (a z + μ * b z + l)) := by
        have hne0 : dot3 N (y z) ≠ 0 := hz'.ne'
        simp only [had, hbd, hγd, hAd, hBd]
        field_simp [hne0]
        ring
      rw [e]
      positivity

end Laminar
