/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenEdges
noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

lemma frozen_face_step (X : Config n k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} (hC : k + 1 ≤ C.card)
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hgn : g ≠ 0)
    (hg : ∀ a ∈ C, 0 ≤ g (X a))
    (hsmall : (C.filter fun a => g (X a) = 0).card < k) :
    ∃ f : (Fin k → ℝ) →ᵃ[ℝ] ℝ, f ≠ 0 ∧ (∀ a ∈ C, 0 ≤ f (X a)) ∧
      (C.filter fun a => g (X a) = 0) ⊂ (C.filter fun a => f (X a) = 0) := by
  let Z := C.filter fun a => g (X a) = 0
  change Z.card < k at hsmall
  obtain ⟨U, hZU, hUC, hU⟩ := Finset.exists_subsuperset_card_eq
    (show Z ⊆ C from Finset.filter_subset _ _) (show Z.card ≤ k + 1 by omega) hC
  have htwo : 1 < (U \ Z).card := by rw [Finset.card_sdiff_of_subset hZU, hU]; omega
  obtain ⟨r, hr, w, hw, hrw⟩ := Finset.one_lt_card.mp htwo
  have hrU := (Finset.mem_sdiff.mp hr).1
  have hrZ := (Finset.mem_sdiff.mp hr).2
  have hwU := (Finset.mem_sdiff.mp hw).1
  have hwZ := (Finset.mem_sdiff.mp hw).2
  obtain ⟨u, hur, hu⟩ := frozen_simplex_coord X hgp hU hrU
  have huZ : ∀ a ∈ Z, u (X a) = 0 := by
    intro a ha
    exact hu a (hZU ha) (by intro he; subst a; exact hrZ ha)
  let N := C.filter fun a => 0 < u (X a)
  have hN : N.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hUC hrU, by rw [hur]; norm_num⟩⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image N (fun a => g (X a) / u (X a)) hN
  obtain ⟨haC, hua⟩ := Finset.mem_filter.mp ha
  have hga : 0 < g (X a) := by
    have hne : g (X a) ≠ 0 := by
      intro hz
      have := huZ a (Finset.mem_filter.mpr ⟨haC, hz⟩)
      linarith
    exact lt_of_le_of_ne (hg a haC) hne.symm
  let t := g (X a) / u (X a)
  have ht : 0 < t := div_pos hga hua
  let f := g - t • u
  have hf : ∀ b ∈ C, 0 ≤ f (X b) := by
    intro b hb
    change 0 ≤ g (X b) - t * u (X b)
    by_cases hub : 0 < u (X b)
    · have hh := hmin b (Finset.mem_filter.mpr ⟨hb, hub⟩)
      have hh' : t * u (X b) ≤ g (X b) := (le_div_iff₀ hub).mp hh
      linarith
    · have hh := mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hub)
      linarith [hg b hb]
  have hfw : 0 < f (X w) := by
    have hgw : 0 < g (X w) := by
      have hne : g (X w) ≠ 0 := fun hz => hwZ (Finset.mem_filter.mpr ⟨hUC hwU, hz⟩)
      exact lt_of_le_of_ne (hg w (hUC hwU)) hne.symm
    change 0 < g (X w) - t * u (X w)
    rw [hu w hwU hrw.symm, mul_zero, sub_zero]
    exact hgw
  refine ⟨f, (by intro he; rw [he] at hfw; exact (lt_irrefl 0) hfw), hf, ?_⟩
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro b hb
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, ?_⟩
    change g (X b) - t * u (X b) = 0
    rw [(Finset.mem_filter.mp hb).2, huZ b hb]; ring
  · intro he
    have hfa : f (X a) = 0 := by
      change g (X a) - g (X a) / u (X a) * u (X a) = 0
      field_simp [ne_of_gt hua]
      ring
    have haZ := he.symm ▸ (Finset.mem_filter.mpr ⟨haC, hfa⟩ : a ∈ C.filter fun a => f (X a) = 0)
    exact (ne_of_gt hga) (Finset.mem_filter.mp haZ).2

lemma frozen_face_in_facet (X : Config n k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} (hC : k + 1 ≤ C.card)
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hgn : g ≠ 0)
    (hg : ∀ a ∈ C, 0 ≤ g (X a)) :
    ∃ F, SupportingIn X C F ∧ (C.filter fun a => g (X a) = 0) ⊆ F := by
  have main : ∀ d : ℕ, ∀ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, g ≠ 0 →
      (∀ a ∈ C, 0 ≤ g (X a)) → k ≤ (C.filter fun a => g (X a) = 0).card + d →
      ∃ F, SupportingIn X C F ∧ (C.filter fun a => g (X a) = 0) ⊆ F := by
    intro d
    induction d with
    | zero =>
      intro f hfn hf hbound
      have hle : (C.filter fun a => f (X a) = 0).card ≤ k :=
        (Finset.card_le_card (show C.filter (fun a => f (X a) = 0) ⊆
          Finset.univ.filter (fun a => f (X a) = 0) from fun a ha =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)).trans
          (gp_zero_card X hgp f hfn)
      refine ⟨C.filter (fun a => f (X a) = 0), ?_, Finset.Subset.refl _⟩
      refine ⟨Finset.filter_subset _ _, by omega, f, ?_, ?_⟩
      · intro a ha; exact (Finset.mem_filter.mp ha).2
      · intro a ha hna
        exact lt_of_le_of_ne (hf a ha) (by intro he; exact hna (Finset.mem_filter.mpr ⟨ha, he.symm⟩))
    | succ d ih =>
      intro f hfn hf hbound
      by_cases hcard : k ≤ (C.filter fun a => f (X a) = 0).card + d
      · exact ih f hfn hf hcard
      · obtain ⟨f', hfn', hf', hss⟩ := frozen_face_step X hgp hC f hfn hf (by omega)
        have hc := Finset.card_lt_card hss
        obtain ⟨F, hF, hsub⟩ := ih f' hfn' hf' (by omega)
        exact ⟨F, hF, hss.subset.trans hsub⟩
  exact main k g hgn hg (by omega)

lemma frozen_edge_in_facet (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} (hC : k + 1 ≤ C.card) {a b : Fin n} (he : CoreEdge X C a b) :
    ∃ F, SupportingIn X C F ∧ a ∈ F ∧ b ∈ F := by
  obtain ⟨ha, hb, hab, g, hga, hgb, hg⟩ := he
  have hex : ∃ c ∈ C, c ≠ a ∧ c ≠ b := by
    by_contra! hn
    have hsub : C ⊆ {a,b} := by
      intro c hc
      by_cases hca : c = a
      · simp [hca]
      · simp [hn c hc hca]
    have hh := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  obtain ⟨c, hc, hca, hcb⟩ := hex
  have hgn : g ≠ 0 := by
    intro he
    have hh := hg c hc hca hcb
    rw [he] at hh
    exact (lt_irrefl 0) hh
  have hnon : ∀ d ∈ C, 0 ≤ g (X d) := by
    intro d hd
    by_cases hda : d = a
    · simpa [hda, hga]
    by_cases hdb : d = b
    · simpa [hdb, hgb]
    exact (hg d hd hda hdb).le
  obtain ⟨F, hF, hsub⟩ := frozen_face_in_facet X hgp hC g hgn hnon
  exact ⟨F, hF, hsub (Finset.mem_filter.mpr ⟨ha,hga⟩), hsub (Finset.mem_filter.mpr ⟨hb,hgb⟩)⟩

end Laminar
