/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipCell
import Laminar.BisectionRelabel

noncomputable section
namespace Laminar
variable {n k : ℕ}

/-- Separation of full-dimensional simplices, with strict vertex signs away from their common facet.
The separation and closure argument is adapted from `hull_inter_eq_of_disjoint_interiors`. -/
lemma flip_separating_form (X : Config n k) (hgp : GeneralPosition X)
    (A B : Finset (Fin n)) (hA : k+1 ≤ A.card) (hB : k+1 ≤ B.card)
    (hF : (A ∩ B).card = k)
    (hd : Disjoint (interior (convexHull ℝ (X '' (A : Set (Fin n)))))
      (interior (convexHull ℝ (X '' (B : Set (Fin n)))))) :
    ∃ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ,
      (∀ c ∈ A ∩ B, g (X c) = 0) ∧
      (∀ x ∈ A, x ∉ B → 0 < g (X x)) ∧
      (∀ y ∈ B, y ∉ A → g (X y) < 0) := by
  classical
  have hIA := gp_hull_interior X hgp A hA
  have hIB := gp_hull_interior X hgp B hB
  obtain ⟨f, u, hfA, hfB⟩ := geometric_hahn_banach_open_open
    (convex_convexHull ℝ _).interior isOpen_interior
    (convex_convexHull ℝ _).interior isOpen_interior hd
  have hle : ∀ x ∈ convexHull ℝ (X '' (A : Set (Fin n))), f x ≤ u := by
    intro x hx
    apply closure_minimal (fun x hx => (hfA x hx).le) (isClosed_Iic.preimage f.continuous)
    simpa [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hIA]
      using subset_closure hx
  have hge : ∀ x ∈ convexHull ℝ (X '' (B : Set (Fin n))), u ≤ f x := by
    intro x hx
    apply closure_minimal (fun x hx => (hfB x hx).le) (isClosed_Ici.preimage f.continuous)
    simpa [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hIB]
      using subset_closure hx
  let g : (Fin k → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ u - f.toLinearMap.toAffineMap
  have hg (x) : g x = u - f x := rfl
  have hgn : g ≠ 0 := by
    obtain ⟨x,hx⟩ := hIA
    intro he
    have he' : g x = 0 := congrArg (fun q : (Fin k → ℝ) →ᵃ[ℝ] ℝ => q x) he
    rw [hg] at he'
    linarith [hfA x hx]
  have hzero (c) (hc : c ∈ A ∩ B) : g (X c) = 0 := by
    rw [hg]
    apply sub_eq_zero.mpr
    exact le_antisymm (hge _ (subset_convexHull ℝ _ ⟨c,(Finset.mem_inter.mp hc).2,rfl⟩))
      (hle _ (subset_convexHull ℝ _ ⟨c,(Finset.mem_inter.mp hc).1,rfl⟩))
  have hZ : Finset.univ.filter (fun c => g (X c) = 0) = A ∩ B := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero c hc⟩
    · rw [hF]; exact gp_zero_card X hgp g hgn
  have hne (c) (hc : c ∉ A ∩ B) : g (X c) ≠ 0 := by
    intro he
    apply hc
    rw [← hZ]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  refine ⟨g,hzero,?_,?_⟩
  · intro x hx hxb
    have hh : 0 ≤ g (X x) := by
      rw [hg]
      exact sub_nonneg.mpr (hle _ (subset_convexHull ℝ _ ⟨x,hx,rfl⟩))
    exact lt_of_le_of_ne hh (hne x (fun h => hxb (Finset.mem_inter.mp h).2)).symm
  · intro y hy hya
    have hh : g (X y) ≤ 0 := by
      rw [hg]
      exact sub_nonpos.mpr (hge _ (subset_convexHull ℝ _ ⟨y,hy,rfl⟩))
    exact lt_of_le_of_ne hh (hne y (fun h => hya (Finset.mem_inter.mp h).1))

lemma flip_pair_of_complement_disjoint (X : Config n k) (hgp : GeneralPosition X)
    (C : Finset (Fin n)) (hC : C.card = k+2) {x y : Fin n}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    (hd : Disjoint (interior (convexHull ℝ (X '' ((C.erase y : Finset (Fin n)) : Set (Fin n)))))
      (interior (convexHull ℝ (X '' ((C.erase x : Finset (Fin n)) : Set (Fin n)))))) :
    PairSplits X C x y := by
  classical
  have hc (a : Fin n) (ha : a ∈ C) : (C.erase a).card = k+1 := by
    rw [Finset.card_erase_of_mem ha,hC]; omega
  have hi : C.erase y ∩ C.erase x = C \ {x,y} := by
    ext c; simp; tauto
  have hcard : (C.erase y ∩ C.erase x).card = k := by
    rw [hi, Finset.card_sdiff_of_subset
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)), hC, Finset.card_pair hxy]
    omega
  obtain ⟨g,hz,hp,hn⟩ := flip_separating_form X hgp (C.erase y) (C.erase x)
    (by rw [hc y hy]) (by rw [hc x hx]) hcard hd
  refine ⟨g,?_, hp x (by simp [hx,hxy]) (by simp), hn y (by simp [hy,hxy.symm]) (by simp)⟩
  intro c hc hcx hcy
  exact hz c (by simp [hc,hcx,hcy])

lemma flip_pull_pair (X : Config n k) (hgp : GeneralPosition X)
    (C : Finset (Fin n)) (hC : C.card = k+2) {x y : Fin n}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) (hs : PairSplits X C x y) :
    cellPull C hC {x,y} ∈ splitPairs (cellConfig X C hC) := by
  classical
  obtain ⟨a,ha⟩ : x ∈ Set.range (C.orderEmbOfFin hC) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨b,hb⟩ : y ∈ Set.range (C.orderEmbOfFin hC) := by
    rw [Finset.range_orderEmbOfFin]; exact hy
  have hab : a ≠ b := by intro h; apply hxy; rw [← ha,← hb,h]
  have he : cellPull C hC {x,y} = {a,b} := by
    rw [← ha,← hb]
    ext i
    simp [cellPull,(C.orderEmbOfFin hC).injective.eq_iff]
  rw [he]
  obtain ⟨g,hz,hp,hn⟩ := hs
  have hs' : PairSplits (cellConfig X C hC) Finset.univ a b := by
    refine ⟨g,?_,?_,?_⟩
    · intro c _ hca hcb
      exact hz _ (C.orderEmbOfFin_mem hC c)
        (fun h => hca ((C.orderEmbOfFin hC).injective (h.trans ha.symm)))
        (fun h => hcb ((C.orderEmbOfFin hC).injective (h.trans hb.symm)))
    · simpa only [cellConfig,ha] using hp
    · simpa only [cellConfig,hb] using hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,Finset.card_pair hab⟩,
    a,b,hab,rfl,(flip_pairSplits_iff _ (cellConfig_gp X hgp C hC) hab).mp hs'⟩

lemma flip_face_pair {T : Finset (Finset (Fin n))} {A B : Finset (Fin n)}
    (hf : InteriorFace k T A B) :
    ∃ x y : Fin n, x ∈ A ∪ B ∧ y ∈ A ∪ B ∧ x ≠ y ∧
      A = (A ∪ B).erase y ∧ B = (A ∪ B).erase x ∧ symmDiff A B = {x,y} := by
  classical
  have hc₁ : (A \ B).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_comm, hf.2.2.2.1, hf.2.2.2.2.2]; omega
  have hc₂ : (B \ A).card = 1 := by
    rw [Finset.card_sdiff, hf.2.2.2.2.1, hf.2.2.2.2.2]; omega
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hc₁
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hc₂
  have hxa : x ∈ A ∧ x ∉ B := Finset.mem_sdiff.mp (by rw [hx]; simp)
  have hyb : y ∈ B ∧ y ∉ A := Finset.mem_sdiff.mp (by rw [hy]; simp)
  have hxy : x ≠ y := by rintro rfl; exact hyb.2 hxa.1
  have hab (c) : c ∈ A ∧ c ∉ B ↔ c = x := by
    simpa only [Finset.mem_sdiff,Finset.mem_singleton] using
      (show c ∈ A \ B ↔ c ∈ ({x} : Finset (Fin n)) by rw [hx])
  have hba (c) : c ∈ B ∧ c ∉ A ↔ c = y := by
    simpa only [Finset.mem_sdiff,Finset.mem_singleton] using
      (show c ∈ B \ A ↔ c ∈ ({y} : Finset (Fin n)) by rw [hy])
  refine ⟨x,y,Finset.mem_union_left _ hxa.1,Finset.mem_union_right _ hyb.1,hxy,?_,?_,?_⟩
  · ext c
    simp only [Finset.mem_erase,Finset.mem_union]
    have := hba c
    constructor
    · intro h; exact ⟨fun he => hyb.2 (he ▸ h),Or.inl h⟩
    · rintro ⟨hne,h|h⟩
      · exact h
      · by_contra hn; exact hne ((hba c).mp ⟨h,hn⟩)
  · ext c
    simp only [Finset.mem_erase,Finset.mem_union]
    constructor
    · intro h; exact ⟨fun he => hxa.2 (he ▸ h),Or.inr h⟩
    · rintro ⟨hne,h|h⟩
      · by_contra hn; exact hne ((hab c).mp ⟨h,hn⟩)
      · exact h
  · ext c
    simp only [Finset.mem_symmDiff,hab,hba,Finset.mem_insert,Finset.mem_singleton]

lemma flip_face_current_splits (X : Config n k) (hgp : GeneralPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp)
    {A B : Finset (Fin n)} (hf : InteriorFace k T A B) (hC : (A ∪ B).card = k+2) :
    cellPull (A ∪ B) hC (symmDiff A B) ∈ splitPairs (cellConfig X (A ∪ B) hC) := by
  obtain ⟨x,y,hx,hy,hxy,hA,hB,hD⟩ := flip_face_pair hf
  have hd := tiling_laminar X ht A hf.1 B hf.2.1 hf.2.2.1
  have hs : PairSplits X (A ∪ B) x y :=
    flip_pair_of_complement_disjoint X hgp _ hC hx hy hxy (by simpa only [← hA,← hB] using hd)
  rw [hD]
  exact flip_pull_pair X hgp _ hC hx hy hxy hs

lemma flip_alternative_splits (X : Config n k) (hgp : GeneralPosition X)
    {T : Finset (Finset (Fin n))} {A B p : Finset (Fin n)}
    (hC : (A ∪ B).card = k+2) (hp : p ∈ flipPairs X T A B) :
    p ⊆ A ∪ B ∧ cellPull (A ∪ B) hC p ∈ splitPairs (cellConfig X (A ∪ B) hC) := by
  classical
  obtain ⟨x,hx,y,hy,hxy,rfl,_,Sp,ht⟩ := hp
  have hne : (A ∪ B).erase y ≠ (A ∪ B).erase x := by
    intro he
    have hm : x ∈ (A ∪ B).erase y := by simp [hx,hxy]
    rw [he] at hm
    exact Finset.notMem_erase _ _ hm
  have hd := tiling_laminar X ht ((A ∪ B).erase y) (by simp [resplit])
    ((A ∪ B).erase x) (by simp [resplit]) hne
  exact ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy),flip_pull_pair X hgp _ hC hx hy hxy
    (flip_pair_of_complement_disjoint X hgp _ hC hx hy hxy hd)⟩

theorem flipPairs_le {k : ℕ} (X : Config n k) (hgp : GeneralPosition X) {T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X Finset.univ ∅ T Sp) {t₁ t₂ : Finset (Fin n)} (hf : InteriorFace k T t₁ t₂)
    (hC : (t₁ ∪ t₂).card = k + 2) :
    (flipPairs X T t₁ t₂).Finite ∧
      (flipPairs X T t₁ t₂).ncard + 1 ≤
        (posSide (cellConfig X (t₁ ∪ t₂) hC)).card.choose 2 +
          (negSide (cellConfig X (t₁ ∪ t₂) hC)).card.choose 2 := by
  classical
  refine ⟨Set.toFinite _,?_⟩
  let F := Finset.univ.filter (fun p => p ∈ flipPairs X T t₁ t₂)
  let q := symmDiff t₁ t₂
  have hcoe : (↑F : Set (Finset (Fin n))) = flipPairs X T t₁ t₂ := by
    ext p; simp [F]
  have hq : q ∉ F := by
    intro h
    obtain ⟨x,_,y,_,_,_,hne,_⟩ := (Finset.mem_filter.mp h).2
    exact hne rfl
  have hsub (p) (hp : p ∈ insert q F) : p ⊆ t₁ ∪ t₂ := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.symmDiff_subset_union
    · exact (flip_alternative_splits X hgp hC (Finset.mem_filter.mp hp).2).1
  have hinj : Set.InjOn (cellPull (t₁ ∪ t₂) hC) (↑(insert q F) : Set (Finset (Fin n))) := by
    intro a ha b hb he
    have hh := congrArg (Finset.image ((t₁ ∪ t₂).orderEmbOfFin hC)) he
    simpa only [cellPull_image _ hC a (hsub a ha),cellPull_image _ hC b (hsub b hb)] using hh
  have hs : (insert q F).image (cellPull (t₁ ∪ t₂) hC) ⊆ splitPairs (cellConfig X (t₁ ∪ t₂) hC) := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact flip_face_current_splits X hgp ht hf hC
    · exact (flip_alternative_splits X hgp hC (Finset.mem_filter.mp ha).2).2
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_iff.mpr hinj,Finset.card_insert_of_notMem hq,
    splitPairs_card _ (cellConfig_gp X hgp _ hC)] at hh
  rw [← hcoe,Set.ncard_coe_finset]
  exact hh

end Laminar
