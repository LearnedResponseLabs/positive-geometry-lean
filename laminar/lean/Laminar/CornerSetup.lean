/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CornerBasic

/-! # Laminar, layer 6 (batch 4): the set-up of `prop:corner`

The data of a hull edge `uv`: its supporting form `g`, its normal `N`, the direction `d = X v - X u`, the vectors
seen from `p_t`, and the signs of the colours. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- The labels other than the ends of the edge. -/
def cornerLabels (u v : Fin n) : Finset (Fin n) := Finset.univ.filter fun z => z ≠ u ∧ z ≠ v

/-- The vector from `p_t` to a labelled point. -/
def cornerVec (X : Config n 3) (u v : Fin n) (t : ℝ) (z : Fin n) : Fin 3 → ℝ := X z - edgePt X u v t

/-- The sign `+1` of the colour `true`, `-1` of the colour `false`. -/
def cornerSgn (c : Fin n → Bool) (z : Fin n) : ℝ := if c z = true then 1 else -1

/-- The sign of the colour of `z` relative to the colour of `v`. -/
def cornerSg (c : Fin n → Bool) (v z : Fin n) : ℝ := cornerSgn c z * cornerSgn c v

/-- The normal of an affine form. -/
def cornerN (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) : Fin 3 → ℝ := fun j => g.linear (Pi.single j 1)

/-- The data of a supporting form of the edge `uv`. -/
def CornerHyp (X : Config n 3) (u v : Fin n) (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) : Prop :=
  g (X u) = 0 ∧ g (X v) = 0 ∧ ∀ z, z ≠ u → z ≠ v → 0 < g (X z)

lemma mem_cornerLabels {u v z : Fin n} : z ∈ cornerLabels u v ↔ z ≠ u ∧ z ≠ v := by
  simp [cornerLabels]

lemma cornerSgn_cases (c : Fin n → Bool) (z : Fin n) : cornerSgn c z = 1 ∨ cornerSgn c z = -1 := by
  unfold cornerSgn; split_ifs <;> simp

lemma cornerSg_cases (c : Fin n → Bool) (v z : Fin n) : cornerSg c v z = 1 ∨ cornerSg c v z = -1 := by
  unfold cornerSg cornerSgn; split_ifs <;> simp

lemma dot3_N (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (x : Fin 3 → ℝ) : dot3 (cornerN g) x = g.linear x := by
  rw [section_linear_dot g.linear x]
  simp [dot3, cornerN, dotProduct, Fin.sum_univ_three]

lemma dot3_smul_right (L d : Fin 3 → ℝ) (r : ℝ) : dot3 L (r • d) = r * dot3 L d := by
  simp [dot3]; ring

lemma dot3_smul_left (L d : Fin 3 → ℝ) (r : ℝ) : dot3 (r • L) d = r * dot3 L d := by
  simp [dot3]; ring

lemma det3_smul_last (p q d : Fin 3 → ℝ) (r : ℝ) : det3 p q (r • d) = r * det3 p q d := by
  simp [det3, detR]; ring

lemma aff_edgePt (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (X : Config n 3) (u v : Fin n) (t : ℝ) :
    g (edgePt X u v t) = (1 - t) * g (X u) + t * g (X v) := by
  unfold edgePt
  rw [g.decomp]
  simp only [Pi.add_apply, map_add, map_smul, smul_eq_mul]
  ring

lemma aff_sub (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (x p : Fin 3 → ℝ) : g.linear (x - p) = g x - g p := by
  have := g.linearMap_vsub x p
  simpa using this

lemma edgePt_sub_u (X : Config n 3) (u v : Fin n) (t : ℝ) :
    X u - edgePt X u v t = (-t) • (X v - X u) := by
  ext i; simp [edgePt]; ring

lemma edgePt_sub_v (X : Config n 3) (u v : Fin n) (t : ℝ) :
    X v - edgePt X u v t = (1 - t) • (X v - X u) := by
  ext i; simp [edgePt]; ring

lemma cornerHyp_exists {X : Config n 3} {u v : Fin n}
    (h : HullFaceIn X Finset.univ {u, v}) : ∃ g, CornerHyp X u v g := by
  obtain ⟨_, g, hg, hp⟩ := h
  refine ⟨g, hg u (by simp), hg v (by simp), fun z hu hv => hp z (Finset.mem_univ z) ?_⟩
  simp [hu, hv]

variable {X : Config n 3} {u v : Fin n} {g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}

lemma cornerHyp_edgePt (hg : CornerHyp X u v g) (t : ℝ) : g (edgePt X u v t) = 0 := by
  rw [aff_edgePt, hg.1, hg.2.1]; ring

lemma cornerHyp_gamma (hg : CornerHyp X u v g) (t : ℝ) {z : Fin n} (hz : z ∈ cornerLabels u v) :
    0 < dot3 (cornerN g) (cornerVec X u v t z) := by
  rw [mem_cornerLabels] at hz
  rw [cornerVec, dot3_N, aff_sub, cornerHyp_edgePt hg, sub_zero]
  exact hg.2.2 z hz.1 hz.2

lemma cornerHyp_normal (hg : CornerHyp X u v g) : dot3 (cornerN g) (X v - X u) = 0 := by
  rw [dot3_N, aff_sub, hg.1, hg.2.1]; ring

lemma dot3_self_pos {d : Fin 3 → ℝ} (hd : d ≠ 0) : 0 < dot3 d d := by
  by_contra hcon
  apply hd
  have h0 : d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 := by
    simp only [dot3] at hcon
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
  ext i; fin_cases i
  · exact h0.1
  · exact h0.2.1
  · exact h0.2.2

lemma cornerDir_pos (hgp : GeneralPosition X) (huv : u ≠ v) : 0 < dot3 (X v - X u) (X v - X u) :=
  dot3_self_pos (sub_ne_zero.mpr (gp_ne X hgp huv).symm)

lemma orient_uv (X : Config n 3) (u v i j : Fin n) (t : ℝ) :
    orient X ![u, v, i, j] = det3 (X v - X u) (cornerVec X u v t i) (cornerVec X u v t j) := by
  simp [orient_eq_det3, det3, detR, cornerVec, edgePt]
  ring

lemma cornerVec_ne (hgp : GeneralPosition X) (huv : u ≠ v) (t : ℝ) {z w : Fin n}
    (hz : z ∈ cornerLabels u v) (hw : w ∈ cornerLabels u v) (hzw : z ≠ w) :
    det3 (X v - X u) (cornerVec X u v t z) (cornerVec X u v t w) ≠ 0 := by
  rw [mem_cornerLabels] at hz hw
  rw [← orient_uv X u v z w t]
  exact orient_ne_zero_of_injective X hgp huv (Ne.symm hz.1) (Ne.symm hw.1) (Ne.symm hz.2) (Ne.symm hw.2) hzw

end Laminar
