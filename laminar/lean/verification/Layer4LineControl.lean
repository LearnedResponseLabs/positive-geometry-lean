/- SPDX-License-Identifier: Apache-2.0 -/
import verification.Layer4ControlData
noncomputable section
namespace Laminar.Layer4Controls
open Laminar Laminar.Layer2bControls Laminar.Layer3Controls
set_option maxHeartbeats 2000000
attribute [local simp] Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

lemma line3_split_only {τ : Finset (Fin 3)} {g : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness line3 Finset.univ ∅ τ g) : τ = {1} := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hw.2.1
  subst τ
  obtain ⟨p,_,hp⟩ := hw.2.2.2.1
  obtain ⟨q,_,hq⟩ := hw.2.2.2.2.1
  have hz := hw.2.2.1 a (Finset.mem_singleton_self _)
  have hl := line3_affine g
  fin_cases a <;> fin_cases p <;> fin_cases q <;> norm_num [line3,Fin.ext_iff] at * <;> try linarith

lemma line3_no_separator : ∀ τ, ¬ SeparatingIn line3 Finset.univ τ := by
  intro τ hs
  obtain ⟨g,hz,hp,hn,hsec⟩ := hs.2.2.2
  have hw : SplitWitness line3 Finset.univ ∅ τ g :=
    ⟨hs.1,hs.2.1,hz,hp,hn,by intro F hF; exact False.elim (Finset.notMem_empty _ hF)⟩
  have he := line3_split_only hw
  exact line3_not_separator (he ▸ hs)

lemma line3_supporting_endpoints {F : Finset (Fin 3)} (hF : SupportingIn line3 Finset.univ F) :
    F = {0} ∨ F = {2} := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hF.2.1
  subst F
  fin_cases a
  · exact Or.inl rfl
  · obtain ⟨_,_,g,hz,hpos⟩ := hF
    have h1 := hz 1 (by simp)
    have h0 := hpos 0 (by simp) (by decide)
    have h2 := hpos 2 (by simp) (by decide)
    have hh := line3_affine g
    linarith
  · exact Or.inr rfl

lemma line3_inherited_split (inh : Finset (Finset (Fin 3)))
    (hinh : ∀ F ∈ inh, SupportingIn line3 Finset.univ F) :
    SplitWitness line3 Finset.univ inh {1} lineForm := by
  have hw := line3_split
  refine ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2.1,?_⟩
  intro F hF
  rcases line3_supporting_endpoints (hinh F hF) with rfl | rfl
  · have hn := affine_nonzero_on_facet line3 {0} (-lineForm) (by
      intro i hi; have he : i = 0 := Finset.mem_singleton.mp hi
      subst i; norm_num [lineForm,line3])
      (a := 0) (by simp) (by norm_num [lineForm,line3])
    intro y hy hz
    apply hn y hy
    change -lineForm y = 0
    rw [hz]; norm_num
  · apply affine_nonzero_on_facet line3 {2} lineForm ?_ (a := 2) (by simp) (by norm_num [lineForm,line3])
    intro i hi
    have he : i = 2 := Finset.mem_singleton.mp hi
    subst i
    norm_num [lineForm,line3]

lemma line3_not_tile {n : ℕ} (X : Config n 1) (e : Fin 3 ↪ Fin n)
    (he : ∀ i, X (e i) = line3 i) {T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X Finset.univ ∅ T Sp) : Finset.univ.map e ∉ T := by
  classical
  intro hmem
  obtain ⟨inh,hr,hterm⟩ := tiling_tile_reached X Reached.root ht _ hmem
  let J := inh.image (frozenPull e)
  have heq : (fun i => X (e i)) = line3 := funext he
  have hmapF : ∀ F ∈ inh, (frozenPull e F).map e = F := by
    intro F hF
    exact frozen_map_pull e (reached_inherited_supporting X hr F hF).1
  have hJ : ∀ F ∈ J, SupportingIn line3 Finset.univ F := by
    intro F hF
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hF
    have hh := (frozen_map_supporting X e Finset.univ (frozenPull e G)).mp
      (by simpa only [hmapF G hG] using reached_inherited_supporting X hr G hG)
    simpa only [heq] using hh
  have hmap : J.image (Finset.map e) = inh := by
    ext F
    constructor
    · intro hF
      obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hF
      obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp hG
      simpa only [hmapF H hH] using hH
    · intro hF
      exact Finset.mem_image.mpr ⟨frozenPull e F,Finset.mem_image.mpr ⟨F,hF,rfl⟩,hmapF F hF⟩
  have hw := (frozen_map_witness X e Finset.univ {1} J lineForm).mpr
    (heq.symm ▸ line3_inherited_split J hJ)
  exact hterm (({1} : Finset (Fin 3)).map e) ⟨lineForm,by simpa only [hmap] using hw⟩

lemma line3_not_frozen : ¬ ∃ (n : ℕ) (X : Config n 1) (e : Fin 3 ↪ Fin n)
    (T Sp : Finset (Finset (Fin n))), GeneralPosition X ∧ (∀ i, X (e i) = line3 i) ∧
      Tiling X Finset.univ ∅ T Sp ∧ Fills X Finset.univ T ∧ Finset.univ.map e ∈ T := by
  rintro ⟨n,X,e,T,Sp,_,he,ht,_,hmem⟩
  exact line3_not_tile X e he ht hmem

theorem control5_dimension_needed : GeneralPosition line3 ∧
    (∀ τ, ¬ SeparatingIn line3 Finset.univ τ) ∧
    (¬ ∃ (n : ℕ) (X : Config n 1) (e : Fin 3 ↪ Fin n) (T Sp : Finset (Finset (Fin n))),
      GeneralPosition X ∧ (∀ i, X (e i) = line3 i) ∧ Tiling X Finset.univ ∅ T Sp ∧
        Fills X Finset.univ T ∧ Finset.univ.map e ∈ T) ∧
    ∀ inh : Finset (Finset (Fin 3)), (∀ F ∈ inh, SupportingIn line3 Finset.univ F) →
      AdmissibleSplit line3 Finset.univ inh {1} ∧ ¬ Terminal line3 Finset.univ inh := by
  refine ⟨line3_gp,line3_no_separator,line3_not_frozen,?_⟩
  intro inh hinh
  have hw := line3_inherited_split inh hinh
  exact ⟨⟨lineForm,hw⟩,fun ht => ht _ ⟨lineForm,hw⟩⟩

end Laminar.Layer4Controls
