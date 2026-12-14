/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenHull
noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

/-- Every pair in a proper exposed face of a general-position hull is an exposed edge.
The face has at most `k` labels; an affine coordinate perturbation selects the pair. -/
lemma frozen_exposed_pair (X : Config n k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} (hC : k + 1 ≤ C.card) {a b : Fin n}
    (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b)
    (f : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hfn : f ≠ 0)
    (hf : ∀ c ∈ C, 0 ≤ f (X c)) (hfa : f (X a) = 0) (hfb : f (X b) = 0) :
    CoreEdge X C a b := by
  let Z := C.filter fun c => f (X c) = 0
  have hZ : Z.card ≤ k := (Finset.card_le_card (show Z ⊆ Finset.univ.filter (fun c => f (X c) = 0) from
    fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)).trans
      (gp_zero_card X hgp f hfn)
  obtain ⟨U, hZU, hUC, hU⟩ := Finset.exists_subsuperset_card_eq
    (show Z ⊆ C from Finset.filter_subset _ _) (show Z.card ≤ k + 1 by omega) hC
  have haU := hZU (Finset.mem_filter.mpr ⟨ha, hfa⟩)
  have hbU := hZU (Finset.mem_filter.mpr ⟨hb, hfb⟩)
  obtain ⟨u, hua, hu⟩ := frozen_simplex_coord X hgp hU haU
  obtain ⟨v, hvb, hv⟩ := frozen_simplex_coord X hgp hU hbU
  let q : (Fin k → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 1 - u - v
  have hqa : q (X a) = 0 := by
    change 1 - u (X a) - v (X a) = 0
    rw [hua, hv a haU hab]; ring
  have hqb : q (X b) = 0 := by
    change 1 - u (X b) - v (X b) = 0
    rw [hvb, hu b hbU hab.symm]; ring
  let M := ∑ c ∈ C, |q (X c)| / f (X c)
  let g : (Fin k → ℝ) →ᵃ[ℝ] ℝ := q + (1 + M) • f
  refine ⟨ha, hb, hab, g, ?_, ?_, ?_⟩
  · change q (X a) + (1 + M) * f (X a) = 0
    rw [hqa, hfa]; ring
  · change q (X b) + (1 + M) * f (X b) = 0
    rw [hqb, hfb]; ring
  · intro c hc hca hcb
    change 0 < q (X c) + (1 + M) * f (X c)
    by_cases hcz : f (X c) = 0
    · have hcU := hZU (Finset.mem_filter.mpr ⟨hc, hcz⟩)
      have hqc : q (X c) = 1 := by
        change 1 - u (X c) - v (X c) = 1
        rw [hu c hcU hca, hv c hcU hcb]; ring
      rw [hqc, hcz]; norm_num
    · have hcp : 0 < f (X c) := lt_of_le_of_ne (hf c hc) (Ne.symm hcz)
      have hm : |q (X c)| / f (X c) ≤ M := by
        dsimp [M]
        exact Finset.single_le_sum (fun d hd => div_nonneg (abs_nonneg (q (X d))) (hf d hd)) hc
      have hh : |q (X c)| ≤ M * f (X c) := (div_le_iff₀ hcp).mp hm
      nlinarith [neg_abs_le (q (X c))]

end Laminar
