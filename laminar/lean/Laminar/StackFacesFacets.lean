/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFacesRotate

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

/-- A nonnegative form can be rotated to a facet while retaining all its zero labels. -/
lemma stackFaces_supporting_form (X : Config n k) (hgp : GeneralPosition X) (S : Finset (Fin n))
    (hc : k + 1 ≤ S.card) (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hg : g ≠ 0)
    (hn : ∀ a ∈ S, 0 ≤ g (X a)) (y : Fin k → ℝ) :
    ∃ F : Finset (Fin n), ∃ f : (Fin k → ℝ) →ᵃ[ℝ] ℝ,
      F ⊆ S ∧ F.card = k ∧ (∀ a ∈ F, f (X a) = 0) ∧
      (∀ a ∈ S, a ∉ F → 0 < f (X a)) ∧
      (∀ a ∈ S, g (X a) = 0 → a ∈ F) ∧ f y ≤ g y := by
  classical
  suffices aux : ∀ d : ℕ, ∀ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, g ≠ 0 →
      (∀ a ∈ S, 0 ≤ g (X a)) → k - (S.filter fun a => g (X a) = 0).card = d →
      ∃ F : Finset (Fin n), ∃ f : (Fin k → ℝ) →ᵃ[ℝ] ℝ,
        F ⊆ S ∧ F.card = k ∧ (∀ a ∈ F, f (X a) = 0) ∧
        (∀ a ∈ S, a ∉ F → 0 < f (X a)) ∧
        (∀ a ∈ S, g (X a) = 0 → a ∈ F) ∧ f y ≤ g y by
    exact aux _ g hg hn rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro g hg hn hd
    let Z := S.filter fun a => g (X a) = 0
    have hZc : Z.card ≤ k := (Finset.card_le_card (show Z ⊆ Finset.univ.filter (fun a => g (X a) = 0) by
      intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)).trans
        (gp_zero_card X hgp g hg)
    by_cases hZeq : Z.card = k
    · refine ⟨Z, g, Finset.filter_subset _ _, hZeq, ?_, ?_, ?_, le_rfl⟩
      · intro a ha; exact (Finset.mem_filter.mp ha).2
      · intro a ha hna
        exact lt_of_le_of_ne (hn a ha) (fun he => hna (Finset.mem_filter.mpr ⟨ha, he.symm⟩))
      · intro a ha hz; exact Finset.mem_filter.mpr ⟨ha, hz⟩
    · obtain ⟨f, hfnz, hfn, hfg, ⟨a, haS, hga, hfa⟩, hfy⟩ :=
        stackFaces_rotate X hgp S hc g hn (by change Z.card < k; omega) y
      let W := S.filter fun a => f (X a) = 0
      have hZW : Z ⊆ W := by
        intro b hb
        obtain ⟨hbS, hbg⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨hbS, hfg b hbS hbg⟩
      have hstrict : Z.card < W.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hZW, ?_⟩
        intro he
        have haZ : a ∈ Z := he.symm ▸ (show a ∈ W from Finset.mem_filter.mpr ⟨haS, hfa⟩)
        exact hga (Finset.mem_filter.mp haZ).2
      obtain ⟨F, u, hFS, hFc, huz, hup, huF, huy⟩ := ih (k - W.card) (by
        change k - Z.card = d at hd
        omega) f hfnz hfn rfl
      exact ⟨F, u, hFS, hFc, huz, hup, fun b hb hz => huF b hb (hfg b hb hz), huy.trans hfy⟩

lemma hullFace_subset_facet (X : Config n k) (hgp : GeneralPosition X) {S A : Finset (Fin n)}
    (hc : k ≤ S.card) (hA : HullFaceIn X S A) (hAc : A.card ≤ k) :
    ∃ F : Finset (Fin n), SupportingIn X S F ∧ A ⊆ F := by
  classical
  by_cases hSc : S.card = k
  · exact ⟨S, (hullFace_supporting X hSc).mp (hullFace_self X S), hA.1⟩
  obtain ⟨hAS, g, hgz, hgpS⟩ := hA
  obtain ⟨q, hqS, hqA⟩ : ∃ q ∈ S, q ∉ A := by
    by_contra! h
    have := Finset.card_le_card h
    omega
  have hgnz : g ≠ 0 := by intro he; have := hgpS q hqS hqA; simpa [he] using this
  have hn : ∀ a ∈ S, 0 ≤ g (X a) := by
    intro a ha
    by_cases haA : a ∈ A
    · exact (hgz a haA).ge
    · exact (hgpS a ha haA).le
  obtain ⟨F, f, hFS, hFc, hfz, hfp, hAF, _⟩ :=
    stackFaces_supporting_form X hgp S (by omega) g hgnz hn (X q)
  exact ⟨F, ⟨hFS, hFc, f, hfz, hfp⟩, fun a ha => hAF a (hAS ha) (hgz a ha)⟩

theorem hullGraph_adj_iff (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X) (hn : k ≤ n) (a b : Fin n) :
    (hullGraph X).Adj a b ↔ a ≠ b ∧ ∃ F : Finset (Fin n), SupportingIn X Finset.univ F ∧ a ∈ F ∧ b ∈ F := by
  classical
  rw [hullGraph_adj_face]
  constructor
  · rintro ⟨hab, hface⟩
    obtain ⟨F, hF, hsub⟩ := hullFace_subset_facet X hgp (by simpa using hn) hface (by
      rw [Finset.card_pair hab]; exact hk)
    exact ⟨hab, F, hF, hsub (by simp), hsub (by simp)⟩
  · rintro ⟨hab, F, hF, ha, hb⟩
    exact ⟨hab, hullFace_subface X hgp ((hullFace_supporting X hF.2.1).mpr hF)
      (by rw [hF.2.1]; omega) (by simp [Finset.insert_subset_iff, ha, hb])⟩

end Laminar
