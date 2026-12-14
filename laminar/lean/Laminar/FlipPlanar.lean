/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipPositive
import Laminar.FlipBridge
import Laminar.StackFacesVertex
import Laminar.FillPieces

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma flip_side_zero_line (p q y : Fin 2 → ℝ) (hpq : p ≠ q) (hy : side2 p q y = 0) :
    ∃ r : ℝ, y = AffineMap.lineMap p q r := by
  unfold side2 at hy
  by_cases h₀ : q 0 - p 0 = 0
  · have h₁ : q 1 - p 1 ≠ 0 := by
      intro h
      apply hpq
      ext i; fin_cases i <;> dsimp <;> linarith
    refine ⟨(y 1-p 1)/(q 1-p 1),?_⟩
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply,Pi.smul_apply,Pi.add_apply,Pi.sub_apply]
    · field_simp
      nlinarith
    · field_simp
      ring
  · refine ⟨(y 0-p 0)/(q 0-p 0),?_⟩
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply,Pi.smul_apply,Pi.add_apply,Pi.sub_apply]
    · field_simp
      ring
    · field_simp
      nlinarith

lemma flip_cp_expose (X : Config n 2) (hcp : ConvexPosition X)
    (C : Finset (Fin n)) {a : Fin n} (ha : a ∈ C) :
    ∃ f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ, f (X a) = 0 ∧
      (∀ b ∈ C, b ≠ a → 0 < f (X b)) ∧
      ∀ y ∈ convexHull ℝ (X '' (C : Set (Fin n))), 0 ≤ f y := by
  have hca : X a ∉ convexHull ℝ (X '' ((C.erase a : Finset (Fin n)) : Set (Fin n))) := by
    intro h
    exact hcp a (convexHull_mono (Set.image_mono (fun b hb => (Finset.mem_erase.mp hb).1)) h)
  obtain ⟨_,f,hf,hpos⟩ := stackFaces_vertex_expose X ha hca
  have hf₀ := hf a (by simp)
  refine ⟨f,hf₀,?_,?_⟩
  · intro b hb hba; exact hpos b hb (by simpa using hba)
  · apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage f)
    rintro _ ⟨b,hb,rfl⟩
    by_cases hba : b = a
    · subst b; exact le_of_eq hf₀.symm
    · exact (hpos b hb (by simpa using hba)).le

lemma flip_planar_chord (X : Config n 2) (hcp : ConvexPosition X)
    (C : Finset (Fin n)) {a b : Fin n} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b)
    {y : Fin 2 → ℝ} (hy : y ∈ convexHull ℝ (X '' (C : Set (Fin n))))
    (hz : side2 (X a) (X b) y = 0) :
    y ∈ convexHull ℝ (X '' (({a,b} : Finset (Fin n)) : Set (Fin n))) := by
  have hX : Function.Injective X := ((convexPosition_iff_convexIndependent X).mp hcp).injective
  obtain ⟨r,rfl⟩ := flip_side_zero_line (X a) (X b) y (fun h => hab (hX h)) hz
  obtain ⟨f,hfa,hfb,hfy⟩ := flip_cp_expose X hcp C ha
  obtain ⟨g,hgb,hga,hgy⟩ := flip_cp_expose X hcp C hb
  have hf := hfy _ hy
  have hg := hgy _ hy
  have hp := hfb b hb hab.symm
  have hq := hga a ha hab
  rw [f.apply_lineMap,hfa] at hf
  rw [g.apply_lineMap,hgb] at hg
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,smul_eq_mul] at hf hg
  have hr : 0 ≤ r := by nlinarith
  have hr1 : r ≤ 1 := by nlinarith
  exact (convex_convexHull ℝ (X '' (({a,b} : Finset (Fin n)) : Set (Fin n)))).lineMap_mem
    (subset_convexHull ℝ _ ⟨a,by simp,rfl⟩)
    (subset_convexHull ℝ _ ⟨b,by simp,rfl⟩) ⟨hr,hr1⟩

/-- Any planar split through two convex-position vertices cuts the hull along their chord. -/
lemma flip_planar_split_section (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {C τ : Finset (Fin n)} {g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C ∅ τ g) :
    convexHull ℝ (X '' (C : Set (Fin n))) ∩ {y | g y = 0} =
      convexHull ℝ (X '' (τ : Set (Fin n))) := by
  classical
  obtain ⟨a,b,hab,hτ⟩ := Finset.card_eq_two.mp hw.2.1
  have ha : a ∈ C := hw.1 (by simp [hτ])
  have hb : b ∈ C := hw.1 (by simp [hτ])
  let v : Fin 2 → ℝ := ![-(X b 1-X a 1),X b 0-X a 0]
  let d := (X b 1-X a 1)*X a 0-(X b 0-X a 0)*X a 1
  let f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
    (dotProductBilin ℝ ℝ v).toAffineMap + AffineMap.const ℝ _ d
  have hf (y : Fin 2 → ℝ) : f y = side2 (X a) (X b) y := by
    change v ⬝ᵥ y+d = _
    simp [v,d,side2,dotProduct,Fin.sum_univ_succ]
    ring
  have hfτ : ∀ c ∈ τ, f (X c) = 0 := by
    intro c hc
    rw [hτ] at hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> rw [hf] <;> unfold side2 <;> ring
  obtain ⟨p,_,hp⟩ := hw.2.2.2.1
  obtain ⟨r,hr⟩ := form_multiple_on X hgp hw.2.1 f g hfτ hw.2.2.1 hp.ne'
  apply Set.Subset.antisymm
  · rintro y ⟨hy,hz⟩
    rw [hτ]
    apply flip_planar_chord X hcp C ha hb hab hy
    rw [← hf,hr]
    change r*g y = 0
    rw [hz,mul_zero]
  · intro y hy
    exact ⟨labels_hull_mono X hw.1 hy,hull_form_zero X τ g hw.2.2.1 y hy⟩

lemma flip_planar_split_separating (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {C τ : Finset (Fin n)} {g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C ∅ τ g) : SeparatingIn X C τ := by
  refine ⟨hw.1,hw.2.1,?_,g,hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2.1,
    flip_planar_split_section X hgp hcp hw⟩
  intro a _ ha
  exact hcp a (convexHull_mono (Set.image_mono (fun b hb => (Finset.mem_erase.mp hb).1)) ha)

lemma flip_planar_split_exists (X : Config n 2) (hgp : GeneralPosition X)
    (C : Finset (Fin n)) (hC : 4 ≤ C.card) :
    ∃ τ g, SplitWitness X C ∅ τ g := by
  classical
  obtain ⟨D,hDC,hD⟩ := Finset.exists_subset_card_eq hC
  by_contra hn
  push_neg at hn
  have hterm : Terminal X D ∅ := by
    intro τ ⟨g,hg⟩
    apply hn τ g
    exact ⟨hg.1.trans hDC,hg.2.1,hg.2.2.1,
      let ⟨a,ha,hp⟩ := hg.2.2.2.1; ⟨a,hDC ha,hp⟩,
      let ⟨b,hb,hq⟩ := hg.2.2.2.2.1; ⟨b,hDC hb,hq⟩,
      hg.2.2.2.2.2⟩
  apply flip_root_not_terminal (cellConfig X D hD) (by decide) (cellConfig_gp X hgp D hD)
  simpa [cellInh] using
    (terminal_cell_iff X D hD ∅ (fun F hF => False.elim (Finset.notMem_empty F hF))).mp hterm

lemma flip_planar_terminal_card (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    (hr : Reached X C inh) (hterm : Terminal X C inh) : C.card ≤ 3 := by
  by_contra hn
  obtain ⟨τ,g,hw⟩ := flip_planar_split_exists X hgp C (by omega)
  have hs := flip_planar_split_separating X hgp hcp hw
  exact hterm τ ⟨g,splitWitness_reached X hgp hr hw hs⟩

lemma flip_planar_fills (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X C inh T Sp) : Fills X C T := by
  induction ht with
  | leaf => exact fills_leaf X _
  | split hw h₁ h₂ ih₁ ih₂ =>
    exact fills_union X ih₁ ih₂ ((section_iff_cover X (splitWitness_empty X hw)).mp
      (flip_planar_split_section X hgp hcp (splitWitness_empty X hw)))

lemma flip_planar_tile_card (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X C inh T Sp) (hr : Reached X C inh) (hC : 3 ≤ C.card) :
    ∀ t ∈ T, t.card = 3 := by
  induction ht with
  | leaf hterm =>
    intro t ht
    have he : t = _ := Finset.mem_singleton.mp ht
    subst t
    have := flip_planar_terminal_card X hgp hcp hr hterm
    omega
  | split hw h₁ h₂ ih₁ ih₂ =>
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact ih₁ (Reached.split hr hw) (child_card_lower X hw) t ht
    · exact ih₂ (Reached.split hr (splitWitness_neg X hw))
        (child_card_lower X (splitWitness_neg X hw)) t ht

lemma flip_planar_tiling_triangulation (X : Config n 2) (hn : 3 ≤ n)
    (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) :
    IsTriangulation X T :=
  ⟨flip_planar_tile_card X hgp hcp ht Reached.root (by simpa using hn),
    flip_planar_fills X hgp hcp ht,tiling_laminar X ht⟩

end Laminar
