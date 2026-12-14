/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualPolygonTriangulation

noncomputable section
open Finset
namespace Laminar
variable {n m k : ℕ}

/-- The canonical tile function depends on its vertex set, independently of enumeration. -/
lemma dual_tile_enumeration (X : Config n k) (t : Finset (Fin n)) (ht : t.card=k+1)
    (s : Fin (k+1) → Fin n) (hs : Function.Injective s) (hmem : ∀ i,s i ∈ t) (x : Fin k → ℝ) :
    tileForm X t x=simplexForm (X ∘ s) x := by
  let e := t.orderIsoOfFin ht
  let g : Fin (k+1) → Fin (k+1) := fun i => e.symm ⟨s i,hmem i⟩
  have hg : Function.Injective g := by
    intro i j hij
    apply hs
    have he := congrArg (fun z : Fin (k+1) => ((e z : t) : Fin n)) hij
    simpa [g] using he
  let σ := Equiv.ofBijective g ⟨hg,Finite.surjective_of_injective hg⟩
  have he : X ∘ s=(X ∘ t.orderEmbOfFin ht) ∘ σ := by
    funext i
    change X (s i)=X (t.orderEmbOfFin ht (σ i))
    apply congrArg X
    change s i=((e (e.symm ⟨s i,hmem i⟩) : t) : Fin n)
    simp
  rw [he,simplexForm_perm,tileForm,dif_pos ht]

lemma dual_tile_image (X : Config n k) (f : Fin m → Fin n) (hf : Function.Injective f)
    (t : Finset (Fin m)) (ht : t.card=k+1) (x : Fin k → ℝ) :
    tileForm X (t.image f) x=tileForm (X ∘ f) t x := by
  rw [dual_tile_enumeration X (t.image f) (by simpa [Finset.card_image_of_injective _ hf] using ht)
    (f ∘ t.orderEmbOfFin ht) (hf.comp (t.orderEmbOfFin ht).injective)
    (fun i => Finset.mem_image.mpr ⟨_,t.orderEmbOfFin_mem ht i,rfl⟩)]
  rw [tileForm,dif_pos ht]
  rfl

lemma dual_union_image (X : Config n k) (f : Fin m → Fin n) (hf : Function.Injective f)
    (T : Finset (Finset (Fin m))) (hcard : ∀ t ∈ T,t.card=k+1) (x : Fin k → ℝ) :
    unionForm X (T.image (Finset.image f)) x=unionForm (X ∘ f) T x := by
  unfold unionForm
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun t ht => dual_tile_image X f hf t (hcard t ht) x
  · exact fun a _ b _ he => Finset.image_injective hf he

lemma dual_triangulation_relabel (X : Config n k) (e : Fin m ≃ Fin n)
    (T : Finset (Finset (Fin n))) (hT : IsTriangulation X T) :
    IsTriangulation (X ∘ e) (T.image (Finset.image e.symm)) := by
  classical
  have hPoints (t : Finset (Fin n)) :
      (X ∘ e) '' ((t.image e.symm : Finset (Fin m)) : Set (Fin m))=X '' (t : Set (Fin n)) := by
    simp [Finset.coe_image,Set.image_image,Function.comp_def]
  have hHull : convexHull ℝ ((X ∘ e) '' ((Finset.univ : Finset (Fin m)) : Set (Fin m)))=
      convexHull ℝ (X '' ((Finset.univ : Finset (Fin n)) : Set (Fin n))) := by
    simp only [Finset.coe_univ,Set.image_univ]
    rw [e.surjective.range_comp X]
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    simpa only [Finset.card_image_of_injective _ e.symm.injective] using hT.1 t ht
  · unfold Fills
    have hFill := hT.2.1
    unfold Fills at hFill
    rw [hHull,← hFill]
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨u,hu,hzu⟩
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
      refine ⟨t,ht,?_⟩
      simpa only [hPoints] using hzu
    · rintro ⟨t,ht,hzt⟩
      refine ⟨t.image e.symm,Finset.mem_image.mpr ⟨t,ht,rfl⟩,?_⟩
      simpa only [hPoints] using hzt
  · intro u hu v hv hne
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
    rw [hPoints,hPoints]
    exact hT.2.2 t ht r hr (fun h => hne (congrArg (Finset.image e.symm) h))

lemma dual_union_relabel (X : Config n k) (e : Fin m ≃ Fin n)
    (T : Finset (Finset (Fin n))) (hcard : ∀ t ∈ T,t.card=k+1) (x : Fin k → ℝ) :
    unionForm (X ∘ e) (T.image (Finset.image e.symm)) x=unionForm X T x := by
  classical
  let U := T.image (Finset.image e.symm)
  have hU (u) (hu : u ∈ U) : u.card=k+1 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    simpa only [Finset.card_image_of_injective _ e.symm.injective] using hcard t ht
  have he := dual_union_image X e e.injective U hU x
  have hcancel : U.image (Finset.image e)=T := by simp [U,Finset.image_image,Function.comp_def]
  rw [hcancel] at he
  exact he.symm

end Laminar
