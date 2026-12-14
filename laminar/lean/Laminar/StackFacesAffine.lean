/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFacesBasic

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

/-- Extend an independent labelled family to an affine basis, then take one coordinate. -/
lemma stackFaces_coord (X : Config n k) (hgp : GeneralPosition X) {T : Finset (Fin n)}
    (hc : T.card ≤ k + 1) {a : Fin n} (ha : a ∈ T) :
    ∃ f : (Fin k → ℝ) →ᵃ[ℝ] ℝ, f (X a) = 1 ∧ ∀ b ∈ T, b ≠ a → f (X b) = 0 := by
  classical
  have hi := hgp T hc
  obtain ⟨U, hU, hiU, hsU⟩ := exists_subset_affineIndependent_affineSpan_eq_top hi.range
  let B : AffineBasis U ℝ (Fin k → ℝ) := ⟨Subtype.val, hiU, by simpa using hsU⟩
  let ia : U := ⟨X a, hU ⟨⟨a, ha⟩, rfl⟩⟩
  refine ⟨B.coord ia, B.coord_apply_eq ia, ?_⟩
  intro b hb hba
  let ib : U := ⟨X b, hU ⟨⟨b, hb⟩, rfl⟩⟩
  change B.coord ia (B ib) = 0
  apply B.coord_apply_ne
  intro he
  have hx : X a = X b := congrArg Subtype.val he
  have hh : (⟨a, ha⟩ : T) = ⟨b, hb⟩ := hi.injective hx
  exact hba (congrArg Subtype.val hh).symm

lemma stackFaces_interpolate (X : Config n k) (hgp : GeneralPosition X) {T : Finset (Fin n)}
    (hc : T.card ≤ k + 1) (w : Fin n → ℝ) :
    ∃ f : (Fin k → ℝ) →ᵃ[ℝ] ℝ, ∀ a ∈ T, f (X a) = w a := by
  classical
  choose f hf using fun a : T => stackFaces_coord X hgp hc a.property
  refine ⟨∑ a : T, w a • f a, ?_⟩
  intro a ha
  change (∑ b : T, w b • f b) (X a) = w a
  let ev : ((Fin k → ℝ) →ᵃ[ℝ] ℝ) →+ ℝ :=
    ⟨⟨fun g => g (X a), rfl⟩, fun _ _ => rfl⟩
  rw [show (∑ b : T, w b • f b) (X a) = ∑ b : T, w b * f b (X a) from
    map_sum ev _ _]
  rw [Finset.sum_eq_single (⟨a, ha⟩ : T)]
  · rw [(hf ⟨a, ha⟩).1, mul_one]
  · intro b _ hba
    rw [(hf b).2 a ha (fun he => hba (Subtype.ext he.symm)), mul_zero]
  · simp

lemma hullFace_small (X : Config n k) (hgp : GeneralPosition X) {S F : Finset (Fin n)}
    (hc : S.card ≤ k + 1) (hFS : F ⊆ S) : HullFaceIn X S F := by
  classical
  obtain ⟨f, hf⟩ := stackFaces_interpolate X hgp hc (fun a => if a ∈ F then 0 else 1)
  refine ⟨hFS, f, ?_, ?_⟩
  · intro a ha; simpa [ha] using hf a (hFS ha)
  · intro a ha hn; rw [hf a ha, if_neg hn]; norm_num

lemma hullFace_empty (X : Config n k) (S : Finset (Fin n)) : HullFaceIn X S ∅ := by
  refine ⟨Finset.empty_subset _, AffineMap.const ℝ _ 1, by simp, ?_⟩
  intro a _ _; norm_num

lemma hullFace_self (X : Config n k) (S : Finset (Fin n)) : HullFaceIn X S S := by
  exact ⟨Finset.Subset.refl _, 0, by simp, by simp⟩

lemma hullFace_restrict (X : Config n k) {S T F : Finset (Fin n)}
    (h : HullFaceIn X S F) (hTS : T ⊆ S) (hFT : F ⊆ T) : HullFaceIn X T F := by
  obtain ⟨_, f, hz, hp⟩ := h
  exact ⟨hFT, f, hz, fun a ha hn => hp a (hTS ha) hn⟩

lemma hullFace_supporting (X : Config n k) {S F : Finset (Fin n)} (hc : F.card = k) :
    HullFaceIn X S F ↔ SupportingIn X S F := by
  exact ⟨fun h => ⟨h.1, hc, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- A sufficiently large positive multiple of one form absorbs another on finitely many labels. -/
lemma stackFaces_perturb (X : Config n k) {S F : Finset (Fin n)}
    (g f : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hg : ∀ a ∈ S, a ∉ F → 0 < g (X a)) :
    ∃ r : ℝ, ∀ a ∈ S, a ∉ F → 0 < (f + r • g) (X a) := by
  classical
  by_cases hne : (S \ F).Nonempty
  · obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (S \ F) (fun a => -f (X a) / g (X a)) hne
    refine ⟨-f (X q) / g (X q) + 1, ?_⟩
    intro a ha hn
    have hh := hmax a (Finset.mem_sdiff.mpr ⟨ha, hn⟩)
    have ht : -f (X a) / g (X a) < -f (X q) / g (X q) + 1 := by linarith
    have ht' := (div_lt_iff₀ (hg a ha hn)).mp ht
    change 0 < f (X a) + (-f (X q) / g (X q) + 1) * g (X a)
    linarith
  · refine ⟨0, ?_⟩
    intro a ha hn
    exact False.elim (hne ⟨a, Finset.mem_sdiff.mpr ⟨ha, hn⟩⟩)

lemma hullFace_subface (X : Config n k) (hgp : GeneralPosition X) {S F A : Finset (Fin n)}
    (hF : HullFaceIn X S F) (hc : F.card ≤ k + 1) (hAF : A ⊆ F) : HullFaceIn X S A := by
  classical
  obtain ⟨hFS, g, hgz, hgpS⟩ := hF
  obtain ⟨f, hf⟩ := stackFaces_interpolate X hgp hc (fun a => if a ∈ A then 0 else 1)
  obtain ⟨r, hr⟩ := stackFaces_perturb X g f hgpS
  refine ⟨hAF.trans hFS, f + r • g, ?_, ?_⟩
  · intro a ha
    change f (X a) + r * g (X a) = 0
    rw [hf a (hAF ha), if_pos ha, hgz a (hAF ha)]; ring
  · intro a ha hn
    by_cases haF : a ∈ F
    · change 0 < f (X a) + r * g (X a)
      rw [hf a haF, if_neg hn, hgz a haF]; norm_num
    · exact hr a ha haF

end Laminar
