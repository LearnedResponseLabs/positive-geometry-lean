/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CornerCrossThm

/-! # Laminar, layer 6 (batch 4): `prop:corner`, the last statement -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- **Sections through a corner, by the crossings** (`prop:corner`): the colouring is separable iff no condition
holds nowhere and, along `uv` from `u` to `v`, every crossing of the third kind (a condition holding on `(t_τ, 1)`)
comes strictly before every crossing of the second (one holding on `(0, t_τ)`). -/
theorem corner_separable_iff_crossings (X : Config n 3) (hgp : GeneralPosition X) (c : Fin n → Bool) {u v : Fin n}
    (huv : u ≠ v) (hedge : HullFaceIn X Finset.univ {u, v}) (hc : c u ≠ c v) :
    Separable X c ↔
      (∀ i j k, Straddling X c u v i j k → 0 < cornerAtU X c u v i j k ∨ 0 < cornerAtV X c u v i j k) ∧
      ∀ i j k i' j' k', Straddling X c u v i j k → Straddling X c u v i' j' k' →
        cornerAtU X c u v i j k < 0 → cornerAtV X c u v i' j' k' < 0 →
          cornerT X u v i j k < cornerT X u v i' j' k' := by
  classical
  rw [corner_separable_iff X hgp c huv hedge hc]
  set S : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun τ => Straddling X c u v τ.1 τ.2.1 τ.2.2 with hS
  have hmem : ∀ τ : Fin n × Fin n × Fin n, τ ∈ S ↔ Straddling X c u v τ.1 τ.2.1 τ.2.2 := by
    intro τ; simp [hS]
  have hcross := crossing_lemma S (fun τ => cornerAtU X c u v τ.1 τ.2.1 τ.2.2)
    (fun τ => cornerAtV X c u v τ.1 τ.2.1 τ.2.2)
    (fun τ hτ => cornerAtU_ne X hgp c huv ((hmem τ).mp hτ))
    (fun τ hτ => cornerAtV_ne X hgp c huv ((hmem τ).mp hτ))
  have hcond : ∀ t ∈ Set.Ioo (0 : ℝ) 1, CornerCond X c u v t ↔
      ∀ τ ∈ S, 0 < (1 - t) * cornerAtU X c u v τ.1 τ.2.1 τ.2.2 + t * cornerAtV X c u v τ.1 τ.2.1 τ.2.2 := by
    intro t ht
    constructor
    · intro H τ hτ
      obtain ⟨ρ, hρ, he⟩ := cornerCond_term X c u v τ.1 τ.2.1 τ.2.2 ht
      have := H τ.1 τ.2.1 τ.2.2 ((hmem τ).mp hτ)
      rw [he] at this
      exact (mul_pos_iff_of_pos_left hρ).mp this
    · intro H i j k hstr
      obtain ⟨ρ, hρ, he⟩ := cornerCond_term X c u v i j k ht
      rw [he]
      exact mul_pos hρ (H (i, j, k) ((hmem (i, j, k)).mpr hstr))
  constructor
  · rintro ⟨t, ht, hC⟩
    have h := hcross.mp ⟨t, ht.1, ht.2, (hcond t ht).mp hC⟩
    refine ⟨fun i j k hstr => h.1 (i, j, k) ((hmem (i, j, k)).mpr hstr),
      fun i j k i' j' k' hstr hstr' hU hV => ?_⟩
    have := h.2 (i, j, k) ((hmem (i, j, k)).mpr hstr) (i', j', k') ((hmem (i', j', k')).mpr hstr') hU hV
    rwa [cornerT_eq X hgp c huv hstr, cornerT_eq X hgp c huv hstr']
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht0, ht1, hφ⟩ := hcross.mpr
      ⟨fun τ hτ => h1 τ.1 τ.2.1 τ.2.2 ((hmem τ).mp hτ), fun τ hτ τ' hτ' hU hV => by
        have := h2 τ.1 τ.2.1 τ.2.2 τ'.1 τ'.2.1 τ'.2.2 ((hmem τ).mp hτ) ((hmem τ').mp hτ') hU hV
        rwa [cornerT_eq X hgp c huv ((hmem τ).mp hτ), cornerT_eq X hgp c huv ((hmem τ').mp hτ')] at this⟩
    exact ⟨t, ⟨ht0, ht1⟩, (hcond t ⟨ht0, ht1⟩).mpr hφ⟩

end Laminar
