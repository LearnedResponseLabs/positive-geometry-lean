/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistOpen
import Laminar.CoexistCorner

noncomputable section
open scoped Matrix
namespace Laminar
variable {n : ℕ}

/-- The exact corner formulas transported through two affine forms. -/
lemma coexist_corner_point (X : Config n 3) {F : Finset (Fin n)}
    {a b c : Fin n} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (g₁ g₂ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) {A B U V W Z k : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (hW : 0 < W) (hZ : 0 < Z) (hk : 0 < k)
    (ha₁ : g₁ (X a) = -A) (ha₂ : g₂ (X a) = -B)
    (hb₁ : g₁ (X b) = -U) (hb₂ : g₂ (X b) = V)
    (hc₁ : g₁ (X c) = W) (hc₂ : g₂ (X c) = -Z)
    (hcross : U * Z < W * V) :
    ∃ q ∈ convexHull ℝ (X '' (F : Set (Fin n))), ∃ δ : ℝ,
      0 < δ ∧ g₁ q = δ * A ∧ g₂ q = δ * k * B ∧
      g₁ (X a) * g₂ q - g₂ (X a) * g₁ q = δ * A * B * (1-k) := by
  obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hs, hx, hy⟩ :=
    coexist_corner_weights hA hB hU hV hW hZ hk hcross
  let w : Fin 3 → ℝ := ![α, β, γ]
  let z : Fin 3 → Fin 3 → ℝ := ![X a, X b, X c]
  let q := ∑ i : Fin 3, w i • z i
  have hw : ∑ i : Fin 3, w i = 1 := by simpa [w, Fin.sum_univ_succ, add_assoc] using hs
  have hq : q ∈ convexHull ℝ (X '' (F : Set (Fin n))) := by
    apply mem_convexHull_of_exists_fintype w z ?_ hw ?_ rfl
    · intro i
      fin_cases i <;> simp [w, hα.le, hβ.le, hγ.le]
    · intro i
      fin_cases i
      · exact ⟨a, ha, rfl⟩
      · exact ⟨b, hb, rfl⟩
      · exact ⟨c, hc, rfl⟩
  have hmap (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) : g q = ∑ i : Fin 3, w i * g (z i) := by
    dsimp only [q]
    rw [← Finset.affineCombination_eq_linear_combination Finset.univ z w hw,
      Finset.map_affineCombination Finset.univ z w hw g,
      Finset.affineCombination_eq_linear_combination Finset.univ (g ∘ z) w hw]
    rfl
  have hq₁ : g₁ q = δ * A := by
    rw [hmap]
    simpa [w, z, Fin.sum_univ_succ, ha₁, hb₁, hc₁, sub_eq_add_neg, mul_neg,
      neg_mul, add_assoc] using hx
  have hq₂ : g₂ q = δ * k * B := by
    rw [hmap]
    simpa [w, z, Fin.sum_univ_succ, ha₂, hb₂, hc₂, sub_eq_add_neg, mul_neg,
      neg_mul, add_assoc] using hy
  refine ⟨q, hq, δ, hδ, hq₁, hq₂, ?_⟩
  rw [ha₁, ha₂, hq₁, hq₂]
  ring

/-- The local two-plane stacking step, with either strict crossing order on the
new opposite edge. The two forms are oriented toward the new label. -/
lemma coexist_extend_corner {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    (X : Config n 3) (hgp : GeneralPosition X) (hstack : Stacking X S K)
    {a b c : Fin n} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (g₁ g₂ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) {A B U V W Z : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (hW : 0 < W) (hZ : 0 < Z)
    (ha₁ : g₁ (X a) = -A) (ha₂ : g₂ (X a) = -B)
    (hb₁ : g₁ (X b) = -U) (hb₂ : g₂ (X b) = V)
    (hc₁ : g₁ (X c) = W) (hc₂ : g₂ (X c) = -Z)
    (hcross : U * Z < W * V) (direction : Bool) :
    ∃ Y : Config n 3, GeneralPosition Y ∧ Stacking Y (insert p S) (insert (insert p F) K) ∧
      (∀ i ∈ S, X i = Y i) ∧ 0 < g₁ (Y p) ∧ 0 < g₂ (Y p) ∧
      (if direction then 0 < g₁ (X a) * g₂ (Y p) - g₂ (X a) * g₁ (Y p)
       else g₁ (X a) * g₂ (Y p) - g₂ (X a) * g₁ (Y p) < 0) := by
  let k : ℝ := if direction then 1/2 else 2
  have hk : 0 < k := by cases direction <;> norm_num [k]
  obtain ⟨q, hq, δ, hδ, hq₁, hq₂, hqd⟩ :=
    coexist_corner_point X ha hb hc g₁ g₂ hA hB hU hV hW hZ hk
      ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hcross
  let D : (Fin 3 → ℝ) → ℝ := fun y => g₁ (X a) * g₂ y - g₂ (X a) * g₁ y
  let O : Set (Fin 3 → ℝ) := {y | 0 < g₁ y ∧ 0 < g₂ y ∧
    if direction then 0 < D y else D y < 0}
  have hg₁ : Continuous g₁ := g₁.continuous_of_finiteDimensional
  have hg₂ : Continuous g₂ := g₂.continuous_of_finiteDimensional
  have hD : Continuous D := by dsimp [D]; fun_prop
  have hO : IsOpen O := by
    cases direction
    · exact (show IsOpen ({y | (0:ℝ) < g₁ y} ∩ ({y | (0:ℝ) < g₂ y} ∩ {y | D y < 0})) from
        (isOpen_lt continuous_const hg₁).inter
        ((isOpen_lt continuous_const hg₂).inter (isOpen_lt hD continuous_const)))
    · exact (show IsOpen ({y | (0:ℝ) < g₁ y} ∩ ({y | (0:ℝ) < g₂ y} ∩ {y | (0:ℝ) < D y})) from
        (isOpen_lt continuous_const hg₁).inter
        ((isOpen_lt continuous_const hg₂).inter (isOpen_lt continuous_const hD)))
  have hqO : q ∈ O := by
    refine ⟨hq₁ ▸ mul_pos hδ hA, hq₂ ▸ mul_pos (mul_pos hδ hk) hB, ?_⟩
    change if direction then 0 < D q else D q < 0
    dsimp [D]
    rw [hqd]
    cases direction
    · apply mul_neg_of_pos_of_neg (mul_pos (mul_pos hδ hA) hB)
      norm_num [k]
    · apply mul_pos (mul_pos (mul_pos hδ hA) hB)
      norm_num [k]
  obtain ⟨Y, hY, hstackY, he, hYO⟩ :=
    coexist_extend_in_open h hp hF hu X hgp hstack hO ⟨q, hq, hqO⟩
  exact ⟨Y, hY, hstackY, he, hYO⟩

end Laminar
