/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualPolygonFrame
import Laminar.DualFanAlgebra

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar

lemma dual_polygon_range_append {m : ℕ} (X : Config (m+4) 2) :
    insert (X (Fin.last (m+3))) (Set.range (X ∘ Fin.castSucc))=Set.range X := by
  ext p
  constructor
  · rintro (rfl|⟨i,rfl⟩)
    · exact Set.mem_range_self _
    · exact Set.mem_range_self _
  · rintro ⟨i,rfl⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact Or.inl rfl
    · exact Or.inr ⟨i,rfl⟩

lemma dual_polygon_ear_common {m : ℕ} (X : Config (m+4) 2) :
    ∀ i : Fin 3, i ≠ 2 → (![X 0,X (Fin.last (m+2)).castSucc,X (Fin.last (m+3))] i) ∈
      Set.range (X ∘ Fin.castSucc) := by
  intro i hi
  fin_cases i
  · exact ⟨0,by simp⟩
  · exact ⟨Fin.last (m+2),rfl⟩
  · exact False.elim (hi rfl)

lemma dual_polygon_ear_generic {m : ℕ} (X : Config (m+4) 2) (x : Fin 2 → ℝ)
    (hgen : Generic X x)
    (hD : (homog ![X 0,X (Fin.last (m+2)).castSucc,X (Fin.last (m+3))]).det ≠ 0) :
    ∀ i, bary ![X 0,X (Fin.last (m+2)).castSucc,X (Fin.last (m+3))] x i ≠ 0 := by
  let f : Fin 3 → Fin (m+4) := ![0,(Fin.last (m+2)).castSucc,Fin.last (m+3)]
  have hf : Function.Injective f := dual_triangle_injective _ _ _ (by change (0 : ℕ) < m + 2; omega) (by change m + 2 < m + 3; omega)
  have he : X ∘ f = ![X 0,X (Fin.last (m+2)).castSucc,X (Fin.last (m+3))] := by
    ext i j; fin_cases i <;> rfl
  intro i
  apply div_ne_zero _ hD
  rw [← he]
  exact forms_generic_update X x hgen f hf i

lemma dual_polygon_append {m : ℕ} (X : Config (m+4) 2) (d : ℝ)
    (hpos : ∀ a b c : Fin (m+4), a < b → b < c → 0 < d * orient X ![a,b,c])
    (x : Fin 2 → ℝ) (hx : x ∈ interior (hull (X ∘ Fin.castSucc))) (hgen : Generic X x) :
    dualVolume (hull X) x = dualVolume (hull (X ∘ Fin.castSucc)) x +
      simplexForm ![X 0,X (Fin.last (m+2)).castSucc,X (Fin.last (m+3))] x := by
  let y : Fin 3 → Fin 2 → ℝ := ![X 0,X (Fin.last (m+2)).castSucc,X (Fin.last (m+3))]
  let S := Set.range (X ∘ Fin.castSucc)
  obtain ⟨hD,hS⟩ := dual_polygon_ear_support X d hpos
  have hy := dual_polygon_ear_common X
  have hn := dual_polygon_ear_generic X x hgen hD
  have hq : bary y x 2 < 0 := by
    have hle := dual_bary_nonpos_hull y hD S 2 (fun p hp => (hS p hp).1) x (interior_subset hx)
    exact lt_of_le_of_ne hle (hn 2)
  have hposx (i : Fin 3) (hi : i ≠ 2) : 0 < bary y x i := by
    have hle := dual_bary_nonneg_hull y hD S i (fun p hp => (hS p hp).2 i hi) x (interior_subset hx)
    exact lt_of_le_of_ne hle (Ne.symm (hn i))
  have h := dual_volume_cap S y x hD 2 hq hposx hy hS hx
  change dualVolume (convexHull ℝ (insert (X (Fin.last (m+3))) S)) x = _ at h
  dsimp only [S] at h
  rw [dual_polygon_range_append] at h
  exact h

lemma dual_polygon_interior_split {m : ℕ} (X : Config (m+4) 2) (d : ℝ)
    (hpos : ∀ a b c : Fin (m+4), a < b → b < c → 0 < d * orient X ![a,b,c])
    (x : Fin 2 → ℝ) (hx : x ∈ interior (hull X)) (hgen : Generic X x) :
    x ∈ interior (hull (X ∘ Fin.castSucc)) ∨
      x ∈ interior (convexHull ℝ (Set.range ![X 0,X (Fin.last (m+2)).castSucc,X (Fin.last (m+3))])) := by
  let y : Fin 3 → Fin 2 → ℝ := ![X 0,X (Fin.last (m+2)).castSucc,X (Fin.last (m+3))]
  let S := Set.range (X ∘ Fin.castSucc)
  obtain ⟨hD,hS⟩ := dual_polygon_ear_support X d hpos
  have hx' : x ∈ interior (convexHull ℝ (insert (y 2) S)) := by
    change x ∈ interior (convexHull ℝ (insert (X (Fin.last (m+3))) S))
    dsimp only [S]
    rwa [dual_polygon_range_append]
  exact dual_hull_attach_interior S ⟨X 0,⟨0,by simp⟩⟩ y hD 2
    (dual_polygon_ear_common X) hS x hx' (dual_polygon_ear_generic X x hgen hD 2)

def dualFirstLabels (m : ℕ) : Fin 3 → Fin (m+3) := fun i => i.castLE (by omega)

lemma dual_polygon_first_in_old {m : ℕ} (X : Config (m+4) 2) :
    convexHull ℝ (Set.range (X ∘ dualFirstLabels (m+1))) ⊆ hull (X ∘ Fin.castSucc) := by
  apply convexHull_mono
  rintro p ⟨i,rfl⟩
  refine ⟨dualFirstLabels m i,?_⟩
  change X ((dualFirstLabels (m+1) i)) = X ((dualFirstLabels m i).castSucc)
  apply congrArg X
  apply Fin.ext
  rfl

lemma dual_polygon_generic_init {m : ℕ} (X : Config (m+4) 2) (x : Fin 2 → ℝ) (h : Generic X x) :
    Generic (X ∘ Fin.castSucc) x := by
  intro f hf
  simpa only [Function.comp_assoc] using h (Fin.castSucc ∘ f) ((Fin.castSucc_injective _).comp hf)

end Laminar
