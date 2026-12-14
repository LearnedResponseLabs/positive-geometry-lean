/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualFanTiling
import Laminar.DualFlipSum

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

lemma dual_fan_tile_hull {m : ℕ} (X : Config (m+3) 2) (i : Fin (m+1)) :
    convexHull ℝ (X '' (({0,i.castSucc.succ,i.succ.succ} : Finset (Fin (m+3))) : Set (Fin (m+3))))=
      dualFanHull X i := by
  unfold dualFanHull
  rw [Set.range_comp]
  congr 2
  simp [dualFanLabels,Matrix.range_cons,Matrix.range_empty]
  ext j
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

lemma dual_fan_triangulation {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3), a < b → b < c → 0 < orient X ![a,b,c]) :
    IsTriangulation X (fanTiles m) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    have hi := (dual_fan_labels_strict m i).injective
    have h0 := hi.ne (by decide : (0:Fin 3) ≠ 1)
    have h1 := hi.ne (by decide : (0:Fin 3) ≠ 2)
    have h2 := hi.ne (by decide : (1:Fin 3) ≠ 2)
    change (dualFanLabels m i 0) ≠ (dualFanLabels m i 1) at h0
    change (dualFanLabels m i 0) ≠ (dualFanLabels m i 2) at h1
    change (dualFanLabels m i 1) ≠ (dualFanLabels m i 2) at h2
    simpa [dualFanLabels] using (show ({dualFanLabels m i 0,dualFanLabels m i 1,dualFanLabels m i 2} : Finset (Fin (m+3))).card=3 by simp [h0,h1,h2])
  · unfold Fills
    have he : X '' ((Finset.univ : Finset (Fin (m+3))) : Set (Fin (m+3)))=Set.range X := by simp
    rw [he]
    change (⋃ t ∈ fanTiles m,convexHull ℝ (X '' (t : Set (Fin (m+3)))))=hull X
    rw [dual_fan_hull_cover X hpos]
    symm
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
      rwa [dual_fan_tile_hull]
    · rintro ⟨t,ht,hp⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨i,(dual_fan_tile_hull X i ▸ hp)⟩
  · intro t ht u hu htu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    rw [dual_fan_tile_hull,dual_fan_tile_hull]
    exact dual_fan_hull_disjoint X hpos i j (fun hij => htu (hij ▸ rfl))

theorem dualVolume_polygon_triangulation {m : ℕ} (X : Config (m + 3) 2)
    (hpos : ∀ a b c : Fin (m + 3), a < b → b < c → 0 < orient X ![a, b, c])
    (T : Finset (Finset (Fin (m + 3)))) (hT : IsTriangulation X T) (x : Fin 2 → ℝ)
    (hx : x ∈ interior (hull X)) (hgen : Generic X x) :
    dualVolume (hull X) x = unionForm X T x := by
  have hgp := dual_polygon_generalPosition X hpos
  have hcp := dual_polygon_convexPosition X hpos
  obtain ⟨Sp,hTiling⟩ := (planar_tiling_iff X (by omega) hgp hcp T).mpr hT
  obtain ⟨SpF,hFan⟩ := (planar_tiling_iff X (by omega) hgp hcp (fanTiles m)).mpr
    (dual_fan_triangulation X hpos)
  have hpath := planar_flip_connected X hgp hcp hFan hTiling
  exact (dualVolume_polygon_fan X hpos x hx hgen).trans
    (dual_flip_path_sum X hgp hcp hFan hpath x hgen)

end Laminar
