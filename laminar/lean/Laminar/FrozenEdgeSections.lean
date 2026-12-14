/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenEdges
noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

def frozenCrossValue (X : Config n k) (g h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (p : Fin n × Fin n) : ℝ :=
  (g (X p.1) * h (X p.2) - g (X p.2) * h (X p.1)) / (g (X p.1) - g (X p.2))

/-- Minimize a second affine form over the intersections of opposite-sign label pairs.
The minimizing pair yields a supporting form, except possibly at zero labels. -/
lemma frozen_cross_min (X : Config n k) (C : Finset (Fin n))
    (g h : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hp : ∃ a ∈ C, 0 < g (X a)) (hn : ∃ b ∈ C, g (X b) < 0) :
    ∃ a ∈ C, ∃ b ∈ C, 0 < g (X a) ∧ g (X b) < 0 ∧
      ∃ r c : ℝ, h (X a) - r * g (X a) = c ∧ h (X b) - r * g (X b) = c ∧
        ∀ v ∈ C, g (X v) ≠ 0 → c ≤ h (X v) - r * g (X v) := by
  let P := C.filter fun a => 0 < g (X a)
  let N := C.filter fun b => g (X b) < 0
  obtain ⟨a₀, ha₀, hpa₀⟩ := hp
  obtain ⟨b₀, hb₀, hnb₀⟩ := hn
  have hne : (P ×ˢ N).Nonempty := ⟨(a₀,b₀), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨ha₀,hpa₀⟩, Finset.mem_filter.mpr ⟨hb₀,hnb₀⟩⟩⟩
  obtain ⟨ab, hab, hmin⟩ := Finset.exists_min_image (P ×ˢ N) (frozenCrossValue X g h) hne
  obtain ⟨⟨ha, hga⟩, ⟨hb, hgb⟩⟩ := by
    simpa only [Finset.mem_product, P, N, Finset.mem_filter] using hab
  let a := ab.1
  let b := ab.2
  let r := (h (X a) - h (X b)) / (g (X a) - g (X b))
  let c := frozenCrossValue X g h ab
  have hd : 0 < g (X a) - g (X b) := by dsimp [a,b]; linarith
  have hea : h (X a) - r * g (X a) = c := by
    dsimp [r, c, frozenCrossValue, a, b]
    field_simp [show g (X ab.1) - g (X ab.2) ≠ 0 from hd.ne']
    ring
  have heb : h (X b) - r * g (X b) = c := by
    dsimp [r, c, frozenCrossValue, a, b]
    field_simp [show g (X ab.1) - g (X ab.2) ≠ 0 from hd.ne']
    ring
  refine ⟨a, ha, b, hb, hga, hgb, r, c, hea, heb, ?_⟩
  intro v hv hvg
  rcases lt_or_gt_of_ne hvg with hvn | hvp
  · have hpair : (a,v) ∈ P ×ˢ N := Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨ha,hga⟩, Finset.mem_filter.mpr ⟨hv,hvn⟩⟩
    have hh := hmin (a,v) hpair
    change c ≤ (g (X a) * h (X v) - g (X v) * h (X a)) / (g (X a) - g (X v)) at hh
    have hh' := (le_div_iff₀ (show 0 < g (X a) - g (X v) by linarith)).mp hh
    have har : h (X a) = c + r * g (X a) := by linarith
    rw [har] at hh'
    nlinarith
  · have hpair : (v,b) ∈ P ×ˢ N := Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hv,hvp⟩, Finset.mem_filter.mpr ⟨hb,hgb⟩⟩
    have hh := hmin (v,b) hpair
    change c ≤ (g (X v) * h (X b) - g (X b) * h (X v)) / (g (X v) - g (X b)) at hh
    have hh' := (le_div_iff₀ (show 0 < g (X v) - g (X b) by linarith)).mp hh
    have hbr : h (X b) = c + r * g (X b) := by linarith
    rw [hbr] at hh'
    nlinarith

/-- A point of a split section below a form nonnegative on its zero labels forces an edge crossing. -/
lemma frozen_section_edge (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X)
    {C τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X C ∅ τ g)
    (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hτ : ∀ a ∈ τ, 0 ≤ h (X a))
    {y : Fin k → ℝ} (hy : y ∈ convexHull ℝ (X '' (C : Set (Fin n)))) (hgy : g y = 0) (hhy : h y < 0) :
    ∃ a b, CoreEdge X C a b ∧ 0 < g (X a) ∧ g (X b) < 0 := by
  obtain ⟨a, ha, b, hb, hga, hgb, r, c, hea, heb, hmin⟩ :=
    frozen_cross_min X C g h hw.2.2.2.1 hw.2.2.2.2.1
  have hgn : g ≠ 0 := by intro he; rw [he] at hga; exact (lt_irrefl 0) hga
  have zeros := gp_zero_labels X hgp hw.2.1 g hgn hw.2.2.1
  have hzτ {v : Fin n} (hv : g (X v) = 0) : v ∈ τ := by
    rw [← zeros]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  have hcn : c < 0 := by
    by_contra hn
    have hc : 0 ≤ c := le_of_not_gt hn
    have hnon : ∀ v ∈ C, 0 ≤ (h - r • g) (X v) := by
      intro v hv
      change 0 ≤ h (X v) - r * g (X v)
      by_cases hz : g (X v) = 0
      · simpa only [hz, mul_zero, sub_zero] using hτ v (hzτ hz)
      · exact hc.trans (hmin v hv hz)
    have hh := frozen_hull_nonneg X C (h - r • g) hnon y hy
    change 0 ≤ h y - r * g y at hh
    rw [hgy, mul_zero, sub_zero] at hh
    exact (not_lt_of_ge hh) hhy
  let f : (Fin k → ℝ) →ᵃ[ℝ] ℝ := h - r • g - AffineMap.const ℝ _ c
  have hf : ∀ v ∈ C, 0 ≤ f (X v) := by
    intro v hv
    change 0 ≤ h (X v) - r * g (X v) - c
    by_cases hz : g (X v) = 0
    · have hh := hτ v (hzτ hz)
      rw [hz, mul_zero]; linarith
    · linarith [hmin v hv hz]
  have hfn : f ≠ 0 := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < τ.card by rw [hw.2.1]; omega)
    have hvz := hw.2.2.1 v hv
    have hvh := hτ v hv
    intro he
    have he' : f (X v) = 0 := congrArg (fun q : (Fin k → ℝ) →ᵃ[ℝ] ℝ => q (X v)) he
    change h (X v) - r * g (X v) - c = 0 at he'
    rw [hvz, mul_zero] at he'
    linarith
  refine ⟨a, b, frozen_exposed_pair X hgp (split_card_lower X hw) ha hb
    (by intro he; subst b; linarith) f hfn hf ?_ ?_, hga, hgb⟩
  · change h (X a) - r * g (X a) - c = 0
    rw [hea, sub_self]
  · change h (X b) - r * g (X b) - c = 0
    rw [heb, sub_self]

end Laminar
