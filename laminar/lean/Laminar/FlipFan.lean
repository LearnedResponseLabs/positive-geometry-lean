/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipQuadrilateral
import Laminar.FlipCounting
import Laminar.FrozenBoundary

set_option maxHeartbeats 1000000

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma flip_face_mono {T U : Finset (Finset (Fin n))} {A B : Finset (Fin n)}
    (h : InteriorFace 2 T A B) (hTU : T ⊆ U) : InteriorFace 2 U A B :=
  ⟨hTU h.1,hTU h.2.1,h.2.2⟩

lemma flip_face_symm {T : Finset (Finset (Fin n))} {A B : Finset (Fin n)}
    (h : InteriorFace 2 T A B) : InteriorFace 2 T B A :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2.1,h.2.2.2.1,by rw [Finset.inter_comm]; exact h.2.2.2.2.2⟩

lemma flip_mixed_face (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (hr : Reached X C inh) (ht : Tiling X C inh T Sp)
    (hcard : ∀ t ∈ T, t.card = 3) (P : Finset (Fin n) → Prop)
    {a b : Finset (Fin n)} (ha : a ∈ T) (hb : b ∈ T) (hpa : P a) (hpb : ¬ P b) :
    ∃ A B, InteriorFace 2 T A B ∧ P A ∧ ¬ P B := by
  classical
  induction ht generalizing a b with
  | leaf =>
    have he := (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
    exact False.elim (hpb (he ▸ hpa))
  | @split C inh τ g T₁ T₂ Sp₁ Sp₂ hw h₁ h₂ ih₁ ih₂ =>
    have hc₁ := fun t ht => hcard t (Finset.mem_union_left T₂ ht)
    have hc₂ := fun t ht => hcard t (Finset.mem_union_right T₁ ht)
    have lift₁ : (∃ A B, InteriorFace 2 T₁ A B ∧ P A ∧ ¬ P B) →
        ∃ A B, InteriorFace 2 (T₁ ∪ T₂) A B ∧ P A ∧ ¬ P B := by
      rintro ⟨A,B,hf,hp⟩
      exact ⟨A,B,flip_face_mono hf Finset.subset_union_left,hp⟩
    have lift₂ : (∃ A B, InteriorFace 2 T₂ A B ∧ P A ∧ ¬ P B) →
        ∃ A B, InteriorFace 2 (T₁ ∪ T₂) A B ∧ P A ∧ ¬ P B := by
      rintro ⟨A,B,hf,hp⟩
      exact ⟨A,B,flip_face_mono hf Finset.subset_union_right,hp⟩
    obtain ⟨u,hu,hτu⟩ := tiling_inherited_carrier X hgp (Reached.split hr hw) h₁
      (Finset.mem_insert_self _ _)
    obtain ⟨v,hv,hτv⟩ := tiling_inherited_carrier X hgp
      (Reached.split hr (splitWitness_neg X hw)) h₂ (Finset.mem_insert_self _ _)
    have huv : u ≠ v := by
      intro he
      have hs := subset_both_children X (tiling_tile_subset X h₁ u hu)
        (he.symm ▸ tiling_tile_subset X h₂ v hv)
      have := Finset.card_le_card hs
      rw [hc₁ u hu,hw.2.1] at this
      omega
    have hi : u ∩ v = τ := Finset.Subset.antisymm
      (subset_both_children X
        (Finset.inter_subset_left.trans (tiling_tile_subset X h₁ u hu))
        (Finset.inter_subset_right.trans (tiling_tile_subset X h₂ v hv)))
      (Finset.subset_inter hτu hτv)
    have hf : InteriorFace 2 (T₁ ∪ T₂) u v :=
      ⟨Finset.mem_union_left _ hu,Finset.mem_union_right _ hv,huv,
        hc₁ u hu,hc₂ v hv,by rw [hi,hw.2.1]⟩
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact lift₁ (ih₁ (Reached.split hr hw) hc₁ ha hb hpa hpb)
    · by_cases hpu : P u
      · by_cases hpv : P v
        · exact lift₂ (ih₂ (a := v) (Reached.split hr (splitWitness_neg X hw)) hc₂ hv hb hpv hpb)
        · exact ⟨u,v,hf,hpu,hpv⟩
      · exact lift₁ (ih₁ (b := u) (Reached.split hr hw) hc₁ ha hu hpa hpu)
    · by_cases hpv : P v
      · by_cases hpu : P u
        · exact lift₁ (ih₁ (a := u) (Reached.split hr hw) hc₁ hu hb hpu hpb)
        · exact ⟨v,u,flip_face_symm hf,hpv,hpu⟩
      · exact lift₂ (ih₂ (b := v) (Reached.split hr (splitWitness_neg X hw)) hc₂ ha hv hpa hpv)
    · exact lift₂ (ih₂ (Reached.split hr (splitWitness_neg X hw)) hc₂ ha hb hpa hpb)

lemma flip_vertex_carrier (X : Config n 2) (hcp : ConvexPosition X)
    {T : Finset (Finset (Fin n))} (hf : Fills X Finset.univ T) (v : Fin n) :
    ∃ A ∈ T, v ∈ A := by
  have hv : X v ∈ convexHull ℝ (X '' ((Finset.univ : Finset (Fin n)) : Set (Fin n))) :=
    subset_convexHull ℝ _ ⟨v,Finset.mem_univ _,rfl⟩
  rw [← hf] at hv
  obtain ⟨A,hA,hvA⟩ := Set.mem_iUnion₂.mp hv
  refine ⟨A,hA,?_⟩
  by_contra hn
  apply hcp v
  apply convexHull_mono (Set.image_mono (show (A : Set (Fin n)) ⊆ {a | a ≠ v} from ?_)) hvA
  intro a ha he
  subst a
  exact hn ha

lemma flip_facet_boundary_or_split (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {C t F : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X C inh T Sp) (htm : t ∈ T) (hF : SupportingIn X t F) :
    SupportingIn X C F ∨ F ∈ Sp := by
  induction ht with
  | leaf =>
    obtain rfl := Finset.mem_singleton.mp htm
    exact Or.inl hF
  | @split C inh τ g T₁ T₂ Sp₁ Sp₂ hw h₁ h₂ ih₁ ih₂ =>
    rcases Finset.mem_union.mp htm with htm | htm
    · rcases ih₁ htm with hs | hs
      · by_cases he : F = τ
        · exact Or.inr (Finset.mem_insert.mpr (Or.inl he))
        · exact Or.inl (frozen_child_supporting_parent X hgp hw
            (flip_planar_split_separating X hgp hcp (splitWitness_empty X hw)) hs he)
      · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_left _ hs))
    · rcases ih₂ htm with hs | hs
      · by_cases he : F = τ
        · exact Or.inr (Finset.mem_insert.mpr (Or.inl he))
        · exact Or.inl (frozen_child_supporting_parent X hgp (splitWitness_neg X hw)
            (flip_planar_split_separating X hgp hcp (splitWitness_empty X (splitWitness_neg X hw))) hs he)
      · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_right _ hs))

lemma flip_fan_split_contains (X : Config n 2) (hgp : GeneralPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp)
    (hcard : ∀ t ∈ T, t.card = 3) (v : Fin n) (hfan : ∀ t ∈ T, v ∈ t)
    {F : Finset (Fin n)} (hF : F ∈ Sp) : v ∈ F := by
  classical
  obtain ⟨hc,A,hA,B,hB,hab,hFA,hFB⟩ := tiling_split_carriers X hgp Reached.root ht
    (fun t ht => by rw [hcard t ht]) F hF
  by_contra hn
  have hsA : insert v F ⊆ A := Finset.insert_subset (hfan A hA) hFA
  have hsB : insert v F ⊆ B := Finset.insert_subset (hfan B hB) hFB
  have hAc : A.card ≤ (insert v F).card := by rw [hcard A hA,Finset.card_insert_of_notMem hn,hc]
  have hBc : B.card ≤ (insert v F).card := by rw [hcard B hB,Finset.card_insert_of_notMem hn,hc]
  exact hab ((Finset.eq_of_subset_of_card_le hsA hAc).symm.trans
    (Finset.eq_of_subset_of_card_le hsB hBc))

lemma flip_boundary_carrier (X : Config n 2) (hgp : GeneralPosition X)
    {T : Finset (Finset (Fin n))} (hf : Fills X Finset.univ T)
    {F : Finset (Fin n)} (hF : SupportingIn X Finset.univ F) :
    ∃ A ∈ T, F ⊆ A := by
  classical
  obtain ⟨a,b,hab,hFab⟩ := Finset.card_eq_two.mp hF.2.1
  have hinj : X a ≠ X b := by
    intro he
    have hai := hgp {a,b} (by simp [Finset.card_pair hab])
    have hh : (⟨a,by simp⟩ : ({a,b} : Finset (Fin n))) = ⟨b,by simp⟩ := hai.injective he
    exact hab (congrArg Subtype.val hh)
  let y := (1/2 : ℝ) • X a + (1/2 : ℝ) • X b
  have hyF : y ∈ convexHull ℝ (X '' (F : Set (Fin n))) := by
    apply (convex_convexHull ℝ (X '' (F : Set (Fin n))))
      (subset_convexHull ℝ _ ⟨a,by rw [hFab]; simp,rfl⟩)
      (subset_convexHull ℝ _ ⟨b,by rw [hFab]; simp,rfl⟩) <;> norm_num
  have hy := labels_hull_mono X (Finset.subset_univ F) hyF
  rw [← hf] at hy
  obtain ⟨A,hA,hyA⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨g,hgz,hgpF⟩ := hF.2.2
  have hgnon (c) (hc : c ∈ A) : 0 ≤ g (X c) := by
    by_cases hcF : c ∈ F
    · exact (hgz c hcF).ge
    · exact (hgpF c (Finset.mem_univ _) hcF).le
  have hgy : g y = 0 := hull_form_zero X F g hgz y hyF
  have hz := hull_zero_cut X A g hgnon hyA hgy
  have he : A.filter (fun c => g (X c) = 0) = A ∩ F := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_inter]
    constructor
    · rintro ⟨hc,hgc⟩
      refine ⟨hc,?_⟩
      by_contra hn
      have := hgpF c (Finset.mem_univ _) hn
      linarith
    · exact fun ⟨hc,hcF⟩ => ⟨hc,hgz c hcF⟩
  rw [he] at hz
  have hya : y ≠ X a := by
    intro he'
    apply hinj
    ext i
    have hh := congrFun he' i
    change (1/2 : ℝ)*X a i+(1/2 : ℝ)*X b i = X a i at hh
    linarith
  have hyb : y ≠ X b := by
    intro he'
    apply hinj
    ext i
    have hh := congrFun he' i
    change (1/2 : ℝ)*X a i+(1/2 : ℝ)*X b i = X b i at hh
    linarith
  refine ⟨A,hA,?_⟩
  rw [hFab]
  apply Finset.insert_subset_iff.mpr
  constructor
  · by_contra hn
    have hs : A ∩ F ⊆ {b} := by
      intro c hc
      obtain ⟨hcA,hcF⟩ := Finset.mem_inter.mp hc
      rw [hFab] at hcF
      simp only [Finset.mem_insert,Finset.mem_singleton] at hcF ⊢
      rcases hcF with rfl | he'; exact False.elim (hn hcA); exact he'
    have hh := labels_hull_mono X hs hz
    simpa [hya,hyb] using hh
  · apply Finset.singleton_subset_iff.mpr
    by_contra hn
    have hs : A ∩ F ⊆ {a} := by
      intro c hc
      obtain ⟨hcA,hcF⟩ := Finset.mem_inter.mp hc
      rw [hFab] at hcF
      simp only [Finset.mem_insert,Finset.mem_singleton] at hcF ⊢
      rcases hcF with he' | rfl; exact he'; exact False.elim (hn hcA)
    have hh := labels_hull_mono X hs hz
    simpa [hya,hyb] using hh

lemma flip_fan_unique (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T U Sp Sp' : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp)
    (hu : Tiling X Finset.univ ∅ U Sp') (hn : 3 ≤ n)
    (v : Fin n) (hTfan : ∀ t ∈ T, v ∈ t) (hUfan : ∀ t ∈ U, v ∈ t) : T = U := by
  classical
  suffices sub : ∀ {T U Sp Sp' : Finset (Finset (Fin n))},
      Tiling X Finset.univ ∅ T Sp → Tiling X Finset.univ ∅ U Sp' →
      (∀ t ∈ T, v ∈ t) → (∀ t ∈ U, v ∈ t) → T ⊆ U from
    Finset.Subset.antisymm (sub ht hu hTfan hUfan) (sub hu ht hUfan hTfan)
  intro T U Sp Sp' ht hu hTfan hUfan A hA
  have hcard := flip_planar_tile_card X hgp hcp ht Reached.root (by simpa using hn)
  have hcard' := flip_planar_tile_card X hgp hcp hu Reached.root (by simpa using hn)
  let F := A.erase v
  have hFc : F.card = 2 := by rw [Finset.card_erase_of_mem (hTfan A hA),hcard A hA]
  have hFs : SupportingIn X A F := by
    have hh := frozen_simplex_facet_supporting X hgp (hcard A hA) (Finset.erase_subset v A)
      hFc (A := ∅) (by simp)
    simpa using hh
  have hboundary : SupportingIn X Finset.univ F := by
    rcases flip_facet_boundary_or_split X hgp hcp ht hA hFs with h | h
    · exact h
    · exact False.elim (Finset.notMem_erase v A (flip_fan_split_contains X hgp ht hcard v hTfan h))
  obtain ⟨B,hB,hFB⟩ := flip_boundary_carrier X hgp (flip_planar_fills X hgp hcp hu) hboundary
  have hAB : A ⊆ B := by
    rw [← Finset.insert_erase (hTfan A hA)]
    exact Finset.insert_subset (hUfan B hB) hFB
  have he : A = B := Finset.eq_of_subset_of_card_le hAB (by rw [hcard A hA,hcard' B hB])
  exact he.symm ▸ hB

end Laminar
