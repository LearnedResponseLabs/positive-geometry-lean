/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SeparatorBoundary
noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma gp_disjoint_hulls (X : Config n k) (hgp : GeneralPosition X) {Z A B : Finset (Fin n)}
    (hc : Z.card ≤ k + 1) (hAZ : A ⊆ Z) (hBZ : B ⊆ Z) (hd : Disjoint A B) :
    Disjoint (convexHull ℝ (X '' (A : Set (Fin n)))) (convexHull ℝ (X '' (B : Set (Fin n)))) := by
  have he (T : Finset (Fin n)) (hTZ : T ⊆ Z) :
      (fun i : Z => X i) '' {i : Z | (i : Fin n) ∈ T} = X '' (T : Set (Fin n)) := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hTZ hi⟩, hi, rfl⟩
  have hh := (hgp Z hc).affineSpan_disjoint_of_disjoint
    (s1 := {i : Z | (i : Fin n) ∈ A}) (s2 := {i : Z | (i : Fin n) ∈ B})
    (Set.disjoint_left.mpr (fun i hi hj => Finset.disjoint_left.mp hd hi hj))
  rw [he A hAZ, he B hBZ] at hh
  exact hh.mono (convexHull_subset_affineSpan _) (convexHull_subset_affineSpan _)

lemma separating_witness (X : Config n k) {S τ : Finset (Fin n)} (hτ : SeparatingIn X S τ) :
    ∃ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, SplitWitness X S ∅ τ g ∧
      convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | g y = 0} = convexHull ℝ (X '' (τ : Set (Fin n))) := by
  obtain ⟨g, hz, hp, hn, hsec⟩ := hτ.2.2.2
  exact ⟨g, ⟨hτ.1, hτ.2.1, hz, hp, hn, by intro F hF; exact False.elim (Finset.notMem_empty _ hF)⟩, hsec⟩

/-- An edge of a separator cannot straddle another separating hyperplane. -/
lemma separating_no_straddle (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {S σ τ : Finset (Fin n)} (hσ : SeparatingIn X S σ) (hτ : SeparatingIn X S τ)
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X S ∅ τ g)
    {p q : Fin n} (hp : p ∈ σ) (hq : q ∈ σ) (hpg : 0 < g (X p)) (hqg : g (X q) < 0) : False := by
  classical
  have hpq : p ≠ q := by intro h; subst q; linarith
  obtain ⟨r, hr, hrp, hrq⟩ : ∃ r ∈ σ, r ≠ p ∧ r ≠ q := by
    by_contra! hn
    have hs : σ ⊆ {p,q} := by
      intro a ha
      by_cases hap : a = p
      · simp [hap]
      · simp [hn a ha hap]
    have := Finset.card_le_card hs
    have hc := hσ.2.1
    have htwo : ({p,q} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨f, hwf, hsecf⟩ := separating_witness X hσ
  obtain ⟨s, _, hsp⟩ := hwf.2.2.2.1
  have hsσ : s ∉ σ := fun h => hsp.ne' (hwf.2.2.1 s h)
  obtain ⟨v, hvr, hv⟩ := gp_facet_coord X hgp hσ.2.1 hsσ hr
  have hd : 0 < g (X p) - g (X q) := by linarith
  let a := -g (X q) / (g (X p) - g (X q))
  let b := g (X p) / (g (X p) - g (X q))
  have ha : 0 < a := div_pos (neg_pos.mpr hqg) hd
  have hb : 0 < b := div_pos hpg hd
  have hab : a + b = 1 := by dsimp [a,b]; field_simp; ring
  let c := a • X p + b • X q
  have hcg : g c = 0 := by
    rw [affine_combo g _ _ a b hab]
    dsimp [a,b]; field_simp; ring
  have hcS : c ∈ convexHull ℝ (X '' (S : Set (Fin n))) :=
    (convex_convexHull ℝ (X '' (S : Set (Fin n)))) (subset_convexHull ℝ _ ⟨p,hσ.1 hp,rfl⟩)
      (subset_convexHull ℝ _ ⟨q,hσ.1 hq,rfl⟩) ha.le hb.le hab
  have hcf : f c = 0 := by
    rw [affine_combo f _ _ a b hab, hwf.2.2.1 p hp, hwf.2.2.1 q hq]; ring
  have hcv : v c = 0 := by
    rw [affine_combo v _ _ a b hab, hv p hp hrp.symm, hv q hq hrq.symm]; ring
  have hcbd := section_face_not_interior X hwf.2.2.1 hsecf v (by
    intro i hi
    by_cases hir : i = r
    · simpa [hir, hvr]
    · simp [hv i hi hir]) hr (by rw [hvr]; norm_num) hcf hcv
  obtain ⟨u, hu, huc, hun⟩ := boundary_support X hgp S (split_card_lower X hw) hcbd
  have hup := hun p (hσ.1 hp)
  have huq := hun q (hσ.1 hq)
  have hcu : a * u (X p) + b * u (X q) = 0 := by
    rw [← affine_combo u _ _ a b hab]; exact huc
  have hup0 : u (X p) = 0 := by nlinarith [mul_nonneg hb.le huq]
  have huq0 : u (X q) = 0 := by nlinarith [mul_nonneg ha.le hup]
  have hcτ : c ∈ convexHull ℝ (X '' (τ : Set (Fin n))) :=
    separating_section X hgp hw hτ ▸ ⟨hcS,hcg⟩
  have hcut := hull_zero_cut X τ u (fun i hi => hun i (hτ.1 hi)) hcτ huc
  let Z := Finset.univ.filter fun i => u (X i) = 0
  let T := τ.filter fun i => u (X i) = 0
  have hAZ : ({p,q} : Finset (Fin n)) ⊆ Z := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [Z, hup0, huq0]
  have hTZ : T ⊆ Z := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have hdis : Disjoint ({p,q} : Finset (Fin n)) T := by
    apply Finset.disjoint_left.mpr
    intro i hi hiT
    have hiτ := (Finset.mem_filter.mp hiT).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hpg.ne' (hw.2.2.1 _ hiτ)
    · exact hqg.ne (hw.2.2.1 _ hiτ)
  have hdisj := gp_disjoint_hulls X hgp (Nat.le_succ_of_le (gp_zero_card X hgp u hu)) hAZ hTZ hdis
  have hca : c ∈ convexHull ℝ (X '' (↑({p,q} : Finset (Fin n)) : Set (Fin n))) :=
    (convex_convexHull ℝ (X '' (↑({p,q} : Finset (Fin n)) : Set (Fin n))))
      (subset_convexHull ℝ _ ⟨p,by simp,rfl⟩)
      (subset_convexHull ℝ _ ⟨q,by simp,rfl⟩) ha.le hb.le hab
  exact Set.disjoint_left.mp hdisj hca hcut

theorem separating_relint_disjoint (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {S σ τ : Finset (Fin n)} (hσ : SeparatingIn X S σ) (hτ : SeparatingIn X S τ) (hne : σ ≠ τ) :
    Disjoint (intrinsicInterior ℝ (convexHull ℝ (X '' (σ : Set (Fin n)))))
      (intrinsicInterior ℝ (convexHull ℝ (X '' (τ : Set (Fin n))))) := by
  classical
  obtain ⟨g, hw, hsec⟩ := separating_witness X hτ
  obtain ⟨p, _, hpg⟩ := hw.2.2.2.1
  have hg : g ≠ 0 := by intro h; rw [h] at hpg; exact (lt_irrefl 0) hpg
  apply Set.disjoint_left.mpr
  intro y hyσ hyτ
  have hy0 := hull_form_zero X τ g hw.2.2.1 y (intrinsicInterior_subset hyτ)
  have no_pos (f : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hwf : SplitWitness X S ∅ τ f) (hyf : f y = 0) :
      ∀ a ∈ σ, ¬ 0 < f (X a) := by
    intro a ha hap
    have hn : ∀ b ∈ σ, 0 ≤ f (X b) := by
      intro b hb
      by_contra h
      exact separating_no_straddle X hk hgp hσ hτ hwf ha hb hap (lt_of_not_ge h)
    have hh := affine_pos_on_intrinsicInterior f (hull_nonneg_form X σ f hn)
      (subset_convexHull ℝ _ ⟨a,ha,rfl⟩) hap hyσ
    linarith
  have hz : ∀ a ∈ σ, g (X a) = 0 := by
    intro a ha
    have h1 := no_pos g hw hy0 a ha
    have h2 := no_pos (-g) (splitWitness_neg X hw) (by simpa using hy0) a ha
    change ¬ 0 < -g (X a) at h2
    linarith
  apply hne
  apply Finset.eq_of_subset_of_card_le ?_ (by rw [hσ.2.1, hτ.2.1])
  intro a ha
  rw [← gp_zero_labels X hgp hτ.2.1 g hg hw.2.2.1]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz a ha⟩
end Laminar
