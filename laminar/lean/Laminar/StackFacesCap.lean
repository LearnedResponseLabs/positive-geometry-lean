/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFacesVertex
import Laminar.StackCap

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

theorem beyondOnly_of_degree (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X) {S N : Finset (Fin n)}
    {v : Fin n} (hv : v ∈ S) (hS : k + 2 ≤ S.card)
    (hc : ∀ a ∈ S, X a ∉ convexHull ℝ (X '' (↑(S.erase a) : Set (Fin n))))
    (hN : ∀ w, w ∈ N ↔ w ∈ S ∧ w ≠ v ∧ HullFaceIn X S {v, w}) (hcard : N.card = k) :
    BeyondOnly X (S.erase v) N v := by
  classical
  have hNS : N ⊆ S := fun a ha => (hN a).mp ha |>.1
  have hvN : v ∉ N := fun ha => (hN v).mp ha |>.2.1 <| rfl
  let T := insert v N
  have hTS : T ⊆ S := Finset.insert_subset hv hNS
  have hTc : T.card = k + 1 := by simp [T, hvN, hcard]
  let B : AffineBasis T ℝ (Fin k → ℝ) :=
    ⟨fun i => X i, hgp T (by omega), by
      rw [show Set.range (fun i : T => X i) = X '' (T : Set (Fin n)) by ext y; simp]
      exact gp_span X hgp T (by omega)⟩
  let iv : T := ⟨v, Finset.mem_insert_self _ _⟩
  have hB : Set.range B = X '' (T : Set (Fin n)) := by
    change Set.range (fun i : T => X i) = X '' (T : Set (Fin n))
    ext y; simp
  have hcoord : ∀ i : T, i ≠ iv → ∀ a ∈ S, 0 ≤ B.coord i (X a) := by
    intro i hi
    have hiv : (i : Fin n) ≠ v := fun he => hi (Subtype.ext he)
    have hiS := hTS i.property
    obtain ⟨F, hF, hvF, hiF⟩ := stackFaces_facet_omit X hgp (by omega) hv hiS hiv (hc v hv)
    have hFT : F ⊆ T := by
      intro a ha
      by_cases hav : a = v
      · simp [T, hav]
      · have hpair : HullFaceIn X S {v,a} := hullFace_subface X hgp
          ((hullFace_supporting X hF.2.1).mpr hF) (by rw [hF.2.1]; omega)
          (by simp [Finset.insert_subset_iff, hvF, ha])
        exact Finset.mem_insert_of_mem ((hN a).mpr ⟨hF.1 ha, hav, hpair⟩)
    obtain ⟨f, hfz, hfp⟩ := hF.2.2
    have hcz : ∀ a ∈ F, B.coord i (X a) = 0 := by
      intro a ha
      let ia : T := ⟨a, hFT ha⟩
      change B.coord i (B ia) = 0
      exact B.coord_apply_ne (fun he => hiF ((congrArg Subtype.val he).symm ▸ ha))
    have hcii : B.coord i (X i) = 1 := B.coord_apply_eq i
    obtain ⟨r, hr⟩ := form_multiple_on X hgp hF.2.1 f (B.coord i) hfz hcz (by rw [hcii]; norm_num)
    have hrpos : 0 < r := by
      have hh := hfp i hiS hiF
      rw [hr] at hh
      change 0 < r * B.coord i (X i) at hh
      simpa [hcii] using hh
    intro a ha
    have hfn : 0 ≤ f (X a) := by
      by_cases haF : a ∈ F
      · exact (hfz a haF).ge
      · exact (hfp a ha haF).le
    rw [hr] at hfn
    change 0 ≤ r * B.coord i (X a) at hfn
    exact nonneg_of_mul_nonneg_right hfn hrpos
  let g := B.coord iv
  have hgv : g (X v) = 1 := B.coord_apply_eq iv
  have hgz : ∀ a ∈ N, g (X a) = 0 := by
    intro a ha
    let ia : T := ⟨a, Finset.mem_insert_of_mem ha⟩
    change B.coord iv (B ia) = 0
    apply B.coord_apply_ne
    intro he
    have he' : v = a := congrArg Subtype.val he
    exact hvN (he'.symm ▸ ha)
  have hneg : ∀ a ∈ S, a ∉ T → g (X a) < 0 := by
    intro a ha haT
    by_contra h
    have hy : X a ∈ convexHull ℝ (X '' (T : Set (Fin n))) := by
      rw [← hB, B.convexHull_eq_nonneg_coord]
      intro i
      by_cases he : i = iv
      · subst i; exact le_of_not_gt h
      · exact hcoord i he a ha
    apply hc a ha
    exact labels_hull_mono X (S := T) (T := S.erase a) (fun b hb => Finset.mem_erase.mpr
      ⟨fun he => haT (he ▸ hb), hTS hb⟩) hy
  obtain ⟨q, hqS, hqT⟩ : ∃ q ∈ S, q ∉ T := by
    by_contra! h
    have := Finset.card_le_card h
    omega
  have hsection : convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | g y = 0} =
      convexHull ℝ (X '' (N : Set (Fin n))) := by
    apply Set.Subset.antisymm
    · rintro y ⟨hy, hgy⟩
      have hyT : y ∈ convexHull ℝ (X '' (T : Set (Fin n))) := by
        rw [← hB, B.convexHull_eq_nonneg_coord]
        intro i
        by_cases he : i = iv
        · subst i; exact (show g y = 0 from hgy).ge
        · exact hull_nonneg_form X S (B.coord i) (hcoord i he) y hy
      have hnon : ∀ a ∈ T, 0 ≤ g (X a) := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · rw [hgv]; norm_num
        · rw [hgz a ha]
      have hcut := hull_zero_cut X T g hnon hyT hgy
      apply labels_hull_mono X ?_ hcut
      intro a ha
      obtain ⟨haT, haz⟩ := Finset.mem_filter.mp ha
      rcases Finset.mem_insert.mp haT with rfl | haN
      · rw [hgv] at haz; norm_num at haz
      · exact haN
    · intro y hy
      exact ⟨labels_hull_mono X hNS hy, hull_form_zero X N g hgz y hy⟩
  have hw : SplitWitness X S ∅ N g := by
    refine ⟨hNS, hcard, hgz, ⟨v, hv, by rw [hgv]; norm_num⟩, ⟨q, hqS, hneg q hqS hqT⟩, ?_⟩
    intro F hF; simp at hF
  have hsep : SeparatingIn X S N := (separatingIn_iff_section X hk hgp hw).mpr hsection
  have hchild : childPts X S N (-g) = S.erase v := by
    ext a
    rw [childPts_mem_iff X hgp (splitWitness_neg X hw), Finset.mem_erase]
    change (a ∈ S ∧ 0 ≤ -g (X a)) ↔ a ≠ v ∧ a ∈ S
    constructor
    · rintro ⟨ha, hag⟩
      refine ⟨?_, ha⟩
      intro he; subst a; rw [hgv] at hag; norm_num at hag
    · rintro ⟨hav, ha⟩
      refine ⟨ha, ?_⟩
      by_cases haN : a ∈ N
      · rw [hgz a haN]; norm_num
      · have haT : a ∉ T := by simpa [T, hav, haN]
        linarith [hneg a ha haT]
  rw [← hchild]
  exact separator_cap_beyond X hgp hw hsep hv (by rw [hgv]; norm_num)

end Laminar
