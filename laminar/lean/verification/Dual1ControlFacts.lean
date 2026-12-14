/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualQuad
import Laminar.DualStacking
import Laminar.DualVolume
import Laminar.FormsTiles
import Laminar.FrozenRelabel
import Laminar.DualFixtures
import Laminar.DualStack
import Laminar.DualBary

set_option maxRecDepth 4096

noncomputable section
open scoped Matrix Pointwise
open Set MeasureTheory
namespace Laminar.Dual1Controls
open Laminar Laminar.DualFixtures
attribute [local simp] Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

/-- The absolute polar is contained in a parallelogram of area twelve. -/
theorem k1_absolute_bound :
    2 * (volume {z : Fin 2 → ℝ | ∀ p ∈ convexHull ℝ (Set.range stdTriangle),
      |∑ i, z i * (p i - (![1/3,1/3] : Fin 2 → ℝ) i)| ≤ 1}).toReal ≤ 24 := by
  let Q : Set (Fin 2 → ℝ) := {z | ∀ p ∈ convexHull ℝ (Set.range stdTriangle),
    |∑ i, z i * (p i - (![1/3,1/3] : Fin 2 → ℝ) i)| ≤ 1}
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![-1/3,-1/3], ![2/3,-1/3]]
  have hAd : A.det = 1/3 := by rw [Matrix.det_fin_two]; norm_num [A]
  have hA : A.det ≠ 0 := by rw [hAd]; norm_num
  have hv : volume ((fun z => (0 : Fin 2 → ℝ) + A.mulVec z) ⁻¹'
      Icc (fun _ => -1) (fun _ => 1)) = ENNReal.ofReal 12 := by
    rw [dual_volume_affine_preimage A 0 hA, Real.volume_Icc_pi, hAd]
    norm_num [Fin.prod_univ_two]
  have hsub : Q ⊆ ((fun z => (0 : Fin 2 → ℝ) + A.mulVec z) ⁻¹'
      Icc (fun _ => -1) (fun _ => 1)) := by
    intro z hz
    have h0 := hz (stdTriangle 0) (subset_convexHull ℝ _ ⟨0, rfl⟩)
    have h1 := hz (stdTriangle 1) (subset_convexHull ℝ _ ⟨1, rfl⟩)
    simp only [stdTriangle, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    change (fun _ => -1) ≤ 0 + A.mulVec z ∧ 0 + A.mulVec z ≤ (fun _ => 1)
    constructor <;> intro i <;> fin_cases i <;>
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      rcases abs_le.mp h0 with ⟨h0l,h0u⟩ <;> rcases abs_le.mp h1 with ⟨h1l,h1u⟩ <;>
      linarith
  have hle : volume Q ≤ ENNReal.ofReal 12 := hv ▸ measure_mono hsub
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  norm_num at hreal
  change 2 * (volume Q).toReal ≤ 24
  linarith

/-- K1 reaches the mutated numerical conclusion and contradicts it. -/
theorem k1_absolute_rejected :
    2 * (volume {z : Fin 2 → ℝ | ∀ p ∈ convexHull ℝ (Set.range stdTriangle),
      |∑ i, z i * (p i - (![1/3,1/3] : Fin 2 → ℝ) i)| ≤ 1}).toReal ≠
        simplexForm stdTriangle ![1/3,1/3] := by
  rw [dual_stdTriangle_centroid_function]
  linarith [k1_absolute_bound]

lemma dual_negative_quadrant_volume : volume (Iic (0 : Fin 2 → ℝ)) = ⊤ := by
  rw [← Set.pi_univ_Iic, volume_pi_pi]
  simp [Fin.prod_univ_two, Real.volume_Iic]

lemma dual_stdTriangle_exterior_volume :
    volume (polarAt (convexHull ℝ (Set.range stdTriangle)) ![-1,-1]) = ⊤ := by
  apply top_unique
  rw [← dual_negative_quadrant_volume]
  apply measure_mono
  rw [polarAt_convexHull]
  intro z hz p hp
  obtain ⟨i,rfl⟩ := hp
  have h0 : z 0 ≤ 0 := hz 0
  have h1 : z 1 ≤ 0 := hz 1
  fin_cases i <;> norm_num [stdTriangle, Fin.sum_univ_two] <;> linarith

/-- K2: removing interiority gives zero on the left and one third on the right. -/
theorem k2_exterior_values :
    2 * (volume (polarAt (convexHull ℝ (Set.range stdTriangle)) ![-1,-1])).toReal = 0 ∧
      simplexForm stdTriangle ![-1,-1] = 1/3 := by
  constructor
  · rw [dual_stdTriangle_exterior_volume]; simp
  · have hb (i : Fin 3) :
        (homog (Function.update stdTriangle i ![-1,-1])).det / (homog stdTriangle).det =
          if i = 0 then 3 else -1 := by
      fin_cases i <;> norm_num [dual_homog_plane_det, stdTriangle, Function.update, Fin.ext_iff]
    rw [simplexForm_eq_bary]
    simp_rw [hb]
    rw [dual_stdTriangle_det]
    norm_num [Fin.prod_univ_succ]

theorem k2_interior_dropped_rejected :
    2 * (volume (polarAt (convexHull ℝ (Set.range stdTriangle)) ![-1,-1])).toReal ≠
      simplexForm stdTriangle ![-1,-1] := by
  rw [k2_exterior_values.1, k2_exterior_values.2]
  norm_num

/-- K3: at base point zero the polar has infinite volume. -/
theorem k3_base_point_dropped :
    dualVolume (convexHull ℝ (Set.range stdTriangle)) 0 = 0 := by
  have ht : volume (polarAt (convexHull ℝ (Set.range stdTriangle)) 0) = ⊤ := by
    apply top_unique
    rw [← dual_negative_quadrant_volume]
    apply measure_mono
    rw [polarAt_convexHull]
    intro z hz p hp
    obtain ⟨i,rfl⟩ := hp
    have h0 : z 0 ≤ 0 := hz 0
    have h1 : z 1 ≤ 0 := hz 1
    fin_cases i <;> norm_num [stdTriangle, Fin.sum_univ_two] <;> linarith
  simp [dualVolume, ht]

theorem k3_base_point_rejected :
    dualVolume (convexHull ℝ (Set.range stdTriangle)) 0 ≠ 27 := by
  rw [k3_base_point_dropped]
  norm_num

/-- K7: the wrong factorial gives eighty-one at the centroid. -/
theorem k7_factorial_values :
    ((2+1).factorial : ℝ) *
      (volume (polarAt (convexHull ℝ (Set.range stdTriangle)) ![1/3,1/3])).toReal = 81 := by
  have h := stdTriangle_centroid
  norm_num [dualVolume, Nat.factorial] at h ⊢
  linarith

theorem k7_factorial_rejected :
    ((2+1).factorial : ℝ) *
      (volume (polarAt (convexHull ℝ (Set.range stdTriangle)) ![1/3,1/3])).toReal ≠ 27 := by
  rw [k7_factorial_values]
  norm_num

end Laminar.Dual1Controls

namespace Laminar.Dual1Controls
open Laminar Laminar.DualFixtures
attribute [local simp] Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

def k5U : Fin 2 → Fin 2 → ℝ := ![![1,0], ![0,1]]
def k5V : Fin 2 → ℝ := ![3,-1]
def k5X : Fin 2 → ℝ := ![1/4,1/4]
def k5Big : Fin 3 → Fin 2 → ℝ := ![![0,0], ![3,-1], ![0,1]]

lemma k5_hull : convexHull ℝ (insert k5V (Set.range stdTriangle)) = convexHull ℝ (Set.range k5Big) := by
  apply Set.Subset.antisymm
  · apply convexHull_min ?_ (convex_convexHull ℝ _)
    intro p hp
    rcases hp with rfl | hp
    · exact subset_convexHull ℝ _ ⟨1,rfl⟩
    obtain ⟨i,rfl⟩ := hp
    fin_cases i
    · exact subset_convexHull ℝ _ ⟨0,rfl⟩
    · apply mem_convexHull_of_exists_fintype (fun _ : Fin 3 => (1/3 : ℝ)) k5Big
      · intro j; norm_num
      · norm_num [Fin.sum_univ_succ]
      · intro j; exact Set.mem_range_self j
      · ext j; fin_cases j <;> norm_num [k5Big, stdTriangle, Fin.sum_univ_succ]
    · exact subset_convexHull ℝ _ ⟨2,rfl⟩
  · apply convexHull_min ?_ (convex_convexHull ℝ _)
    rintro p ⟨i,rfl⟩
    apply subset_convexHull ℝ _
    fin_cases i
    · exact Or.inr ⟨0,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨2,rfl⟩

lemma k5_big_function : simplexForm k5Big k5X = 144/7 := by
  have hd : (homog k5Big).det = 3 := by norm_num [dual_homog_plane_det, k5Big]
  have hb (i : Fin 3) : (homog (Function.update k5Big i k5X)).det / (homog k5Big).det =
      (![7/12,1/12,1/3] : Fin 3 → ℝ) i := by
    fin_cases i <;> norm_num [dual_homog_plane_det, k5Big, k5X, Function.update, Fin.ext_iff]
  rw [simplexForm_eq_bary]
  simp_rw [hb]
  rw [hd]
  norm_num [Fin.prod_univ_succ]

/-- K5 reaches different values despite the other stacking assumptions. -/
theorem k5_values :
    dualVolume (convexHull ℝ (insert k5V (Set.range stdTriangle))) k5X = 144/7 ∧
    dualVolume (convexHull ℝ (Set.range stdTriangle)) k5X +
      simplexForm (Fin.snoc (α := fun _ => Fin 2 → ℝ) k5U k5V) k5X = 256/7 := by
  have hD : (homog stdTriangle).det ≠ 0 := by rw [dual_stdTriangle_det]; norm_num
  have hx : ∀ i, 0 < (homog (Function.update stdTriangle i k5X)).det / (homog stdTriangle).det := by
    intro i; fin_cases i <;> norm_num [dual_homog_plane_det, stdTriangle, k5X, Function.update, Fin.ext_iff]
  have hbD : (homog k5Big).det ≠ 0 := by norm_num [dual_homog_plane_det, k5Big]
  have hbx : ∀ i, 0 < (homog (Function.update k5Big i k5X)).det / (homog k5Big).det := by
    intro i; fin_cases i <;> norm_num [dual_homog_plane_det, k5Big, k5X, Function.update, Fin.ext_iff]
  constructor
  · rw [k5_hull, dualVolume_simplex k5Big k5X hbD hbx, k5_big_function]
  · rw [dualVolume_simplex stdTriangle k5X hD hx]
    have hbase : simplexForm stdTriangle k5X = 32 := by
      have hb (i : Fin 3) : (homog (Function.update stdTriangle i k5X)).det / (homog stdTriangle).det =
          (![1/2,1/4,1/4] : Fin 3 → ℝ) i := by
        fin_cases i <;> norm_num [dual_homog_plane_det, stdTriangle, k5X, Function.update, Fin.ext_iff]
      rw [simplexForm_eq_bary]
      simp_rw [hb]
      rw [dual_stdTriangle_det]
      norm_num [Fin.prod_univ_succ]
    rw [hbase]
    let y := Fin.snoc (α := fun _ => Fin 2 → ℝ) k5U k5V
    have hd : (homog y).det = -1 := by norm_num [y, dual_homog_plane_det, k5U, k5V, Fin.snoc]
    have hb (i : Fin 3) : (homog (Function.update y i k5X)).det / (homog y).det =
        (![7/4,-1/4,-1/2] : Fin 3 → ℝ) i := by
      fin_cases i <;> norm_num [y, dual_homog_plane_det, k5U, k5V, k5X, Fin.snoc, Function.update, Fin.ext_iff]
    change 32 + simplexForm y k5X = 256/7
    rw [simplexForm_eq_bary]
    simp_rw [hb]
    rw [hd]
    norm_num [Fin.prod_univ_succ]

end Laminar.Dual1Controls

namespace Laminar.Dual1Controls
open Laminar Laminar.DualFixtures
attribute [local simp] Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

/-- All retained hypotheses of K5, and the specific facet whose support condition fails. -/
theorem k5_hypothesis_isolation :
    (∀ i, k5U i ∈ Set.range stdTriangle) ∧
    k5X ∈ interior (convexHull ℝ (Set.range stdTriangle)) ∧
    (∀ p ∈ Set.range stdTriangle,
      0 ≤ (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) k5U p)).det *
        (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) k5U k5X)).det) ∧
    (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) k5U k5X)).det ≠ 0 ∧
    (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) k5U k5V)).det *
      (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) k5U k5X)).det < 0 ∧
    (∀ i, (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) (Function.update k5U i k5V) k5X)).det ≠ 0) ∧
    (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) (Function.update k5U 1 k5V) (stdTriangle 2))).det *
      (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) (Function.update k5U 1 k5V) k5X)).det < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · apply dual_simplex_interior stdTriangle k5X (by rw [dual_stdTriangle_det]; norm_num)
    intro i
    fin_cases i <;> norm_num [bary, dual_homog_plane_det, stdTriangle, k5X, Function.update, Fin.ext_iff]
  · rintro p ⟨i,rfl⟩
    fin_cases i <;> norm_num [dual_homog_plane_det, stdTriangle, k5U, k5X, Fin.snoc]
  · norm_num [dual_homog_plane_det, k5U, k5X, Fin.snoc]
  · norm_num [dual_homog_plane_det, k5U, k5X, k5V, Fin.snoc]
  · intro i
    fin_cases i <;> norm_num [dual_homog_plane_det, k5U, k5X, k5V, Fin.snoc, Function.update, Fin.ext_iff]
  · norm_num [dual_homog_plane_det, k5U, k5X, k5V, stdTriangle, Fin.snoc, Function.update, Fin.ext_iff]

theorem k5_hnew_dropped_rejected :
    dualVolume (convexHull ℝ (insert k5V (Set.range stdTriangle))) k5X ≠
      dualVolume (convexHull ℝ (Set.range stdTriangle)) k5X +
        simplexForm (Fin.snoc (α := fun _ => Fin 2 → ℝ) k5U k5V) k5X := by
  rw [k5_values.1, k5_values.2]
  norm_num

end Laminar.Dual1Controls

namespace Laminar.Dual1Controls
open Laminar Laminar.DualFixtures
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.vecHead Matrix.vecTail

def k4Square : Config 4 2 := ![![0,0],![1,0],![1,1],![0,1]]
def k4Center : Fin 2 → ℝ := ![1/2,1/2]

lemma dual_simplex_facet_zero (y : Fin 3 → Fin 2 → ℝ) (x : Fin 2 → ℝ) (i : Fin 3)
    (hi : (homog (Function.update y i x)).det=0) : simplexForm y x=0 := by
  have hp : (∏ j, (homog (Function.update y j x)).det)=0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  simp [simplexForm,hp]

lemma dual_fan_one (X : Config 4 2) (x : Fin 2 → ℝ) :
    unionForm X (fanTiles 1) x = simplexForm (X ∘ ![0,1,2]) x + simplexForm (X ∘ ![0,2,3]) x := by
  have hfan : fanTiles 1 = ({({0,1,2} : Finset (Fin 4)),{0,2,3}} : Finset (Finset (Fin 4))) := by decide +kernel
  have ha : tileForm X {0,1,2} x = simplexForm (X ∘ ![0,1,2]) x :=
    forms_tile_ordered X _ _ (by decide) (by decide +kernel) (by decide +kernel) x
  have hb : tileForm X {0,2,3} x = simplexForm (X ∘ ![0,2,3]) x :=
    forms_tile_ordered X _ _ (by decide) (by decide +kernel) (by decide +kernel) x
  rw [hfan,unionForm,Finset.sum_pair (by decide),ha,hb]

lemma k4_fan_zero : unionForm k4Square (fanTiles 1) k4Center=0 := by
  rw [dual_fan_one]
  have ha : simplexForm (k4Square ∘ ![0,1,2]) k4Center=0 := by
    apply dual_simplex_facet_zero _ _ 1
    norm_num [dual_homog_plane_det,k4Square,k4Center,Function.comp_def,Function.update,Fin.ext_iff]
  have hb : simplexForm (k4Square ∘ ![0,2,3]) k4Center=0 := by
    apply dual_simplex_facet_zero _ _ 2
    norm_num [dual_homog_plane_det,k4Square,k4Center,Function.comp_def,Function.update,Fin.ext_iff]
  rw [ha,hb,zero_add]

lemma k4_polar_boxes :
    Icc (fun _ : Fin 2 => (-1:ℝ)) (fun _ => 1) ⊆ polarAt (hull k4Square) k4Center ∧
    polarAt (hull k4Square) k4Center ⊆ Icc (fun _ : Fin 2 => (-2:ℝ)) (fun _ => 2) := by
  rw [hull,polarAt_convexHull]
  constructor
  · intro z hz p hp
    obtain ⟨i,rfl⟩ := hp
    have h0l := hz.1 0
    have h0u := hz.2 0
    have h1l := hz.1 1
    have h1u := hz.2 1
    fin_cases i <;> norm_num [k4Square,k4Center,Fin.sum_univ_two] <;> linarith
  · intro z hz
    have h0 := hz (k4Square 0) ⟨0,rfl⟩
    have h1 := hz (k4Square 1) ⟨1,rfl⟩
    have h2 := hz (k4Square 2) ⟨2,rfl⟩
    have h3 := hz (k4Square 3) ⟨3,rfl⟩
    norm_num [k4Square,k4Center,Fin.sum_univ_two] at h0 h1 h2 h3
    constructor <;> intro i <;> fin_cases i <;> dsimp <;> linarith

/-- K4: even at a diagonal intersection the dual volume is strictly positive. -/
theorem k4_dual_positive : 0 < dualVolume (hull k4Square) k4Center := by
  have hlow : ENNReal.ofReal 4 ≤ volume (polarAt (hull k4Square) k4Center) := by
    have h := measure_mono (μ := volume) k4_polar_boxes.1
    norm_num [Real.volume_Icc_pi,Fin.prod_univ_two] at h
    simpa using h
  have hupp : volume (polarAt (hull k4Square) k4Center) ≤ ENNReal.ofReal 16 := by
    have h := measure_mono (μ := volume) k4_polar_boxes.2
    norm_num [Real.volume_Icc_pi,Fin.prod_univ_two] at h
    simpa using h
  have hn : volume (polarAt (hull k4Square) k4Center) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) hlow)
  have ht : volume (polarAt (hull k4Square) k4Center) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupp
  unfold dualVolume
  exact mul_pos (by norm_num) (ENNReal.toReal_pos hn ht)

theorem k4_generic_dropped_rejected : dualVolume (hull k4Square) k4Center ≠
    unionForm k4Square (fanTiles 1) k4Center := by
  rw [k4_fan_zero]
  exact ne_of_gt k4_dual_positive

lemma k4_quarter_interior : (![1/4,1/4] : Fin 2 → ℝ) ∈ interior (hull k4Square) := by
  have hsub : convexHull ℝ (Set.range stdTriangle) ⊆ hull k4Square := by
    apply convexHull_mono
    rintro p ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩
  apply interior_mono hsub
  apply dual_simplex_interior stdTriangle _ (by rw [dual_stdTriangle_det]; norm_num)
  intro i
  fin_cases i <;> norm_num [bary,dual_homog_plane_det,stdTriangle,Function.update,Fin.ext_iff]

lemma k4_retained_hypotheses :
    (∀ a b c : Fin 4, a < b → b < c → 0 < orient k4Square ![a,b,c]) ∧
    k4Center ∈ interior (hull k4Square) ∧ ¬ Generic k4Square k4Center := by
  refine ⟨?_,?_,?_⟩
  · intro a b c hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      norm_num [orient,dual_homog_plane_det,k4Square,Function.comp_def,Fin.lt_def] at *
  · have h := (convex_convexHull ℝ (Set.range k4Square)).combo_interior_self_mem_interior
      k4_quarter_interior (subset_convexHull ℝ _ (Set.mem_range_self 2))
      (a := (2/3:ℝ)) (b := (1/3:ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have he : k4Center = (2/3:ℝ) • (![1/4,1/4] : Fin 2 → ℝ) + (1/3:ℝ) • k4Square 2 := by
      ext i
      fin_cases i <;> norm_num [k4Center,k4Square]
    rw [he]
    exact h
  · intro hgen
    have h := hgen ![0,2] (by decide +kernel)
    norm_num [dual_homog_plane_det,k4Square,k4Center,Function.comp_def,Fin.snoc,
      Fin.castLT,Fin.lt_def,Fin.ext_iff] at h

def k6Bad : Config 4 2 := ![![0,0],![1,1],![1,0],![0,1]]
def k6Point : Fin 2 → ℝ := ![1/3,1/5]

lemma k6_bad_eq : k6Bad = k4Square ∘ Equiv.swap (1:Fin 4) 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [k6Bad,k4Square,Function.comp_def,Equiv.swap_apply_def,Fin.ext_iff]

lemma k6_range : Set.range k6Bad = Set.range k4Square := by
  rw [k6_bad_eq]
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨Equiv.swap (1:Fin 4) 2 i,rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨Equiv.swap (1:Fin 4) 2 i,?_⟩
    simp [Function.comp_def]

lemma k6_square_gp : GeneralPosition k4Square := by
  have ht : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      (homog ![k4Square a,k4Square b,k4Square c]).det ≠ 0 := by
    intro a b c hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [dual_homog_plane_det,k4Square] at *
  apply (generalPosition_iff_orient_ne_zero (by norm_num) k4Square).mpr
  intro f hf
  have he : k4Square ∘ f = ![k4Square (f 0),k4Square (f 1),k4Square (f 2)] := by
    ext i j; fin_cases i <;> rfl
  change (homog (k4Square ∘ f)).det ≠ 0
  rw [he]
  exact ht _ _ _ (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))

lemma k6_square_generic : Generic k4Square k6Point := by
  intro f hf
  have he : f = ![f 0,f 1] := by ext i; fin_cases i <;> rfl
  have hn : f 0 ≠ f 1 := hf.ne (by decide)
  rw [he]
  generalize h0 : f 0=a at hn ⊢
  generalize h1 : f 1=b at hn ⊢
  fin_cases a <;> fin_cases b <;> norm_num [Fin.ext_iff] at hn <;>
    norm_num [dual_homog_plane_det,k4Square,k6Point,Function.comp_def,Fin.snoc,
      Fin.castLT,Fin.ext_iff,Fin.lt_def]

lemma k6_bad_gp : GeneralPosition k6Bad := by
  rw [k6_bad_eq]
  exact frozen_map_gp k4Square k6_square_gp (Equiv.swap (1:Fin 4) 2).toEmbedding

lemma k6_bad_generic : Generic k6Bad k6Point := by
  rw [k6_bad_eq]
  intro f hf
  simpa only [Function.comp_assoc] using k6_square_generic
    ((Equiv.swap (1:Fin 4) 2) ∘ f) ((Equiv.swap (1:Fin 4) 2).injective.comp hf)

lemma k6_standard_bary (i : Fin 3) :
    (homog (Function.update stdTriangle i k6Point)).det / (homog stdTriangle).det =
      (![7/15,1/3,1/5] : Fin 3 → ℝ) i := by
  fin_cases i <;> norm_num [dual_homog_plane_det,stdTriangle,k6Point,Function.update,Fin.ext_iff]

lemma k6_standard_value : simplexForm stdTriangle k6Point=225/7 := by
  rw [simplexForm_eq_bary]
  simp_rw [k6_standard_bary]
  rw [dual_stdTriangle_det]
  norm_num [Fin.prod_univ_succ]

lemma k6_dual_value : dualVolume (hull k6Bad) k6Point=225/8 := by
  have h2 : k4Square ∘ (2:Fin 4).succAbove=stdTriangle := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h0 : k4Square ∘ (0:Fin 4).succAbove = ![k4Square 1,k4Square 2,k4Square 3] := by
    ext i j; fin_cases i <;> rfl
  let c : Fin 4 → ℝ := ![1,-1,1,-1]
  have hc0 : ∑ i,c i=0 := by norm_num [c,Fin.sum_univ_succ]
  have hcX : ∑ i,c i • k4Square i=0 := by
    ext j; fin_cases j <;> norm_num [c,k4Square,Fin.sum_univ_succ]
  have hr : ∀ i, i ≠ (2:Fin 4) → i ≠ 0 → c i < 0 := by
    intro i hi h0
    fin_cases i <;> norm_num [c,Fin.ext_iff] at *
  have hx : k6Point ∈ convexHull ℝ (k4Square '' {i | i ≠ (2:Fin 4)}) := by
    rw [← dual_range_omit,h2]
    apply interior_subset
    apply dual_simplex_interior _ _ (by rw [dual_stdTriangle_det]; norm_num)
    intro i
    change 0 < (homog (Function.update stdTriangle i k6Point)).det / (homog stdTriangle).det
    rw [k6_standard_bary]
    fin_cases i <;> norm_num
  have h := dual_circuit_pair k4Square k6_square_gp c hc0 hcX 2 0 (by decide)
    (by norm_num [c]) (by norm_num [c]) hr k6Point k6_square_generic hx
  rw [h2,h0,k6_standard_value] at h
  have ho : simplexForm ![k4Square 1,k4Square 2,k4Square 3] k6Point = -225/56 := by
    let y := ![k4Square 1,k4Square 2,k4Square 3]
    have hd : (homog y).det=1 := by norm_num [y,dual_homog_plane_det,k4Square]
    have hb (i : Fin 3) : (homog (Function.update y i k6Point)).det / (homog y).det =
        (![4/5,-7/15,2/3] : Fin 3 → ℝ) i := by
      fin_cases i <;> norm_num [y,dual_homog_plane_det,k4Square,k6Point,Function.update,Fin.ext_iff]
    change simplexForm y k6Point = _
    rw [simplexForm_eq_bary]
    simp_rw [hb]
    rw [hd]
    norm_num [Fin.prod_univ_succ]
  rw [ho] at h
  change dualVolume (convexHull ℝ (Set.range k6Bad)) k6Point=_
  rw [k6_range]
  norm_num at h
  exact h

lemma k6_fan_value : unionForm k6Bad (fanTiles 1) k6Point=2475/28 := by
  rw [dual_fan_one]
  have he : k6Bad ∘ ![0,2,3]=stdTriangle := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [he,k6_standard_value]
  let y := k6Bad ∘ ![0,1,2]
  have hd : (homog y).det= -1 := by norm_num [y,dual_homog_plane_det,k6Bad,Function.comp_def]
  have hb (i : Fin 3) : (homog (Function.update y i k6Point)).det / (homog y).det =
      (![2/3,1/5,2/15] : Fin 3 → ℝ) i := by
    fin_cases i <;> norm_num [y,dual_homog_plane_det,k6Bad,k6Point,Function.comp_def,Function.update,Fin.ext_iff]
  change simplexForm y k6Point + 225/7 = 2475/28
  rw [simplexForm_eq_bary]
  simp_rw [hb]
  rw [hd]
  norm_num [Fin.prod_univ_succ]

theorem k6_order_replaced_rejected : dualVolume (hull k6Bad) k6Point ≠
    unionForm k6Bad (fanTiles 1) k6Point := by
  rw [k6_dual_value,k6_fan_value]
  norm_num

/-- The reordered labels retain convex position, checked by strict exposing affine maps. -/
lemma k6_bad_convex : ConvexPosition k6Bad := by
  let coeff : Fin 4 → Fin 3 → ℝ := ![![0,1,1],![2,-1,-1],![1,-1,1],![1,1,-1]]
  let g : Fin 4 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := fun i =>
    AffineMap.const ℝ (Fin 2 → ℝ) (coeff i 0) +
      ((coeff i 1) • (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) +
        (coeff i 2) • (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)).toAffineMap
  have hg (i : Fin 4) (z : Fin 2 → ℝ) : g i z = coeff i 0 + coeff i 1*z 0 + coeff i 2*z 1 := by
    simp [g,add_assoc]
  have hown (i : Fin 4) : g i (k6Bad i)=0 := by
    rw [hg]
    fin_cases i <;> norm_num [coeff,k6Bad]
  have hother (i j : Fin 4) (hij : j ≠ i) : 1 ≤ g i (k6Bad j) := by
    rw [hg]
    fin_cases i <;> fin_cases j <;> norm_num [coeff,k6Bad,Fin.ext_iff] at *
  intro i hi
  have hh : convexHull ℝ (k6Bad '' {j | j ≠ i}) ⊆ (g i) ⁻¹' Ici 1 := by
    apply convexHull_min ?_ ((convex_Ici (1:ℝ)).affine_preimage (g i))
    rintro p ⟨j,hj,rfl⟩
    exact hother i j hj
  have h := hh hi
  change 1 ≤ g i (k6Bad i) at h
  rw [hown] at h
  norm_num at h

lemma k6_bad_interior : k6Point ∈ interior (hull k6Bad) := by
  have hsub : convexHull ℝ (Set.range stdTriangle) ⊆ hull k6Bad := by
    apply convexHull_mono
    rintro p ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  apply interior_mono hsub
  apply dual_simplex_interior _ _ (by rw [dual_stdTriangle_det]; norm_num)
  intro i
  change 0 < (homog (Function.update stdTriangle i k6Point)).det / (homog stdTriangle).det
  rw [k6_standard_bary]
  fin_cases i <;> norm_num

theorem k6_retained_hypotheses :
    GeneralPosition k6Bad ∧ ConvexPosition k6Bad ∧
    k6Point ∈ interior (hull k6Bad) ∧ Generic k6Bad k6Point :=
  ⟨k6_bad_gp,k6_bad_convex,k6_bad_interior,k6_bad_generic⟩

end Laminar.Dual1Controls


namespace Laminar.Dual1Controls
open Laminar Laminar.DualFixtures
attribute [local simp] Matrix.cons_val_three Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

def k4PolarMatrix : Matrix (Fin 2) (Fin 2) ℝ := ![![1/2,1/2],![1/2,-1/2]]

lemma k4_polar_linear : polarAt (hull k4Square) k4Center=
    (fun z => (0 : Fin 2 → ℝ)+k4PolarMatrix.mulVec z) ⁻¹'
      Icc (fun _ => -1) (fun _ => 1) := by
  unfold hull
  rw [polarAt_convexHull]
  ext z
  constructor
  · intro hz
    have h0 := hz (k4Square 0) ⟨0,rfl⟩
    have h1 := hz (k4Square 1) ⟨1,rfl⟩
    have h2 := hz (k4Square 2) ⟨2,rfl⟩
    have h3 := hz (k4Square 3) ⟨3,rfl⟩
    norm_num [k4Square,k4Center,Fin.sum_univ_two] at h0 h1 h2 h3
    change (fun _ => -1) ≤ 0+k4PolarMatrix.mulVec z ∧ 0+k4PolarMatrix.mulVec z ≤ (fun _ => 1)
    constructor <;> intro i <;> fin_cases i <;>
      norm_num [k4PolarMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> linarith
  · intro hz
    have h0l := hz.1 0
    have h0u := hz.2 0
    have h1l := hz.1 1
    have h1u := hz.2 1
    norm_num [k4PolarMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0l h0u h1l h1u
    rintro p ⟨i,rfl⟩
    fin_cases i <;> norm_num [k4Square,k4Center,Fin.sum_univ_two] <;> linarith

lemma k4_exact_polar_volume : volume (polarAt (hull k4Square) k4Center)=ENNReal.ofReal 8 := by
  have hdet : k4PolarMatrix.det= -1/2 := by rw [Matrix.det_fin_two];norm_num [k4PolarMatrix]
  rw [k4_polar_linear,dual_volume_affine_preimage k4PolarMatrix 0 (by rw [hdet];norm_num),
    Real.volume_Icc_pi,hdet]
  norm_num [Fin.prod_univ_two]

theorem k4_exact_values : dualVolume (hull k4Square) k4Center=16 ∧
    unionForm k4Square (fanTiles 1) k4Center=0 := by
  constructor
  · rw [dualVolume,k4_exact_polar_volume]
    norm_num
  · exact k4_fan_zero

lemma control_volume_graph (a b : ℝ) (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) :
    volume {w : Fin 2 → ℝ | w 0 ∈ Icc a b ∧ w 1 ∈ Icc (f (w 0)) (g (w 0))}=
      ∫⁻ t in Icc a b,ENNReal.ofReal (g t-f t) := by
  let R : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (f p.1) (g p.1)}
  have hR : MeasurableSet R := measurableSet_region_between_cc hf hg measurableSet_Icc
  have he : {w : Fin 2 → ℝ | w 0 ∈ Icc a b ∧ w 1 ∈ Icc (f (w 0)) (g (w 0))}=
      MeasurableEquiv.finTwoArrow ⁻¹' R := by ext w; rfl
  rw [he,(volume_preserving_finTwoArrow ℝ).measure_preimage hR.nullMeasurableSet]
  exact dual_volume_region_cc volume hf hg measurableSet_Icc

def k1Hexagon : Set (Fin 2 → ℝ) :=
  {w | -1 ≤ w 0 ∧ w 0 ≤ 1 ∧ -1 ≤ w 1 ∧ w 1 ≤ 1 ∧ -1 ≤ w 0+w 1 ∧ w 0+w 1 ≤ 1}

def k1HexPos : Set (Fin 2 → ℝ) := {w | w 0 ∈ Icc 0 1 ∧ w 1 ∈ Icc (-1) (1-w 0)}
def k1HexNeg : Set (Fin 2 → ℝ) := {w | w 0 ∈ Icc (-1) 0 ∧ w 1 ∈ Icc (-1-w 0) 1}

lemma k1_hex_pos_volume : volume k1HexPos=ENNReal.ofReal (3/2) := by
  rw [show k1HexPos={w : Fin 2 → ℝ | w 0 ∈ Icc 0 1 ∧ w 1 ∈ Icc (-1) (1-w 0)} from rfl,
    control_volume_graph 0 1 (fun _ => -1) (fun t => 1-t) measurable_const (by fun_prop)]
  have he (t : ℝ) : (1-t)-(-1)=2-t := by ring
  simp_rw [he]
  have hi : IntegrableOn (fun t : ℝ => 2-t) (Icc 0 1) := (continuous_const.sub continuous_id).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      intervalIntegral.integral_sub (f := fun _ : ℝ => (2:ℝ)) (g := fun t : ℝ => t)
        intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)]
    norm_num
  · exact (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun t ht => by change 0 ≤ 2-t; linarith [ht.2])

lemma k1_hex_neg_volume : volume k1HexNeg=ENNReal.ofReal (3/2) := by
  rw [show k1HexNeg={w : Fin 2 → ℝ | w 0 ∈ Icc (-1) 0 ∧ w 1 ∈ Icc (-1-w 0) 1} from rfl,
    control_volume_graph (-1) 0 (fun t => -1-t) (fun _ => 1) (by fun_prop) measurable_const]
  have he (t : ℝ) : 1-(-1-t)=2+t := by ring
  simp_rw [he]
  have hi : IntegrableOn (fun t : ℝ => 2+t) (Icc (-1) 0) := (continuous_const.add continuous_id).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 0),
      intervalIntegral.integral_add (f := fun _ : ℝ => (2:ℝ)) (g := fun t : ℝ => t)
        intervalIntegrable_const (continuous_id.intervalIntegrable (-1) 0)]
    norm_num
  · exact (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun t ht => by change 0 ≤ 2+t; linarith [ht.1])

lemma k1_hex_union : k1Hexagon=k1HexPos ∪ k1HexNeg := by
  ext w
  simp only [k1Hexagon,k1HexPos,k1HexNeg,mem_setOf_eq,mem_union,mem_Icc]
  constructor
  · intro hw
    by_cases h : 0 ≤ w 0
    · exact Or.inl ⟨⟨h,hw.2.1⟩,hw.2.2.1,by linarith [hw.2.2.2.2.2]⟩
    · exact Or.inr ⟨⟨hw.1,le_of_not_ge h⟩,by linarith [hw.2.2.2.2.1],hw.2.2.2.1⟩
  · rintro (⟨⟨h0,h1⟩,h2,h3⟩|⟨⟨h0,h1⟩,h2,h3⟩)
    · exact ⟨by linarith,h1,h2,by linarith,by linarith,by linarith⟩
    · exact ⟨h0,by linarith,by linarith,h3,by linarith,by linarith⟩

lemma k1_hex_overlap_null : volume (k1HexPos ∩ k1HexNeg)=0 := by
  have hsub : k1HexPos ∩ k1HexNeg ⊆ Icc (![0,-1] : Fin 2 → ℝ) ![0,1] := by
    intro w hw
    obtain ⟨hp,hn⟩ := hw
    change (w 0 ∈ Icc 0 1 ∧ w 1 ∈ Icc (-1) (1-w 0)) at hp
    change (w 0 ∈ Icc (-1) 0 ∧ w 1 ∈ Icc (-1-w 0) 1) at hn
    constructor <;> intro i <;> fin_cases i <;> simp <;> linarith [hp.1.1,hp.1.2,hp.2.1,hp.2.2,hn.1.1,hn.1.2,hn.2.1,hn.2.2]
  apply le_antisymm _ (by positivity)
  have h := measure_mono (μ := volume) hsub
  have hz : volume (Icc (![0,-1] : Fin 2 → ℝ) ![0,1])=0 := by rw [Real.volume_Icc_pi];norm_num [Fin.prod_univ_two]
  rwa [hz] at h

lemma k1_hex_volume : volume k1Hexagon=ENNReal.ofReal 3 := by
  have hm : MeasurableSet k1HexNeg := by
    exact ((isClosed_Icc.preimage (continuous_apply 0)).inter
      ((isClosed_le (continuous_const.sub (continuous_apply 0)) (continuous_apply 1)).inter
        (isClosed_le (continuous_apply 1) continuous_const))).measurableSet
  have he := measure_union_add_inter (μ := volume) k1HexPos hm
  rw [k1_hex_overlap_null,add_zero,k1_hex_pos_volume,k1_hex_neg_volume] at he
  rw [k1_hex_union,he,← ENNReal.ofReal_add (by norm_num : 0 ≤ (3/2 : ℝ)) (by norm_num : 0 ≤ (3/2 : ℝ))]
  norm_num

lemma control_abs_convexHull {k : ℕ} (S : Set (Fin k → ℝ)) (x : Fin k → ℝ) :
    {z : Fin k → ℝ | ∀ p ∈ convexHull ℝ S,|∑ i,z i*(p i-x i)| ≤ 1}=
      {z : Fin k → ℝ | ∀ p ∈ S,|∑ i,z i*(p i-x i)| ≤ 1} := by
  ext z
  constructor
  · intro hz p hp;exact hz p (subset_convexHull ℝ S hp)
  · intro hz
    have hu : z ∈ polarAt S x := fun p hp => (abs_le.mp (hz p hp)).2
    have hl : -z ∈ polarAt S x := by
      intro p hp
      simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
      linarith [(abs_le.mp (hz p hp)).1]
    have hu' : z ∈ polarAt (convexHull ℝ S) x := by rw [polarAt_convexHull];exact hu
    have hl' : -z ∈ polarAt (convexHull ℝ S) x := by rw [polarAt_convexHull];exact hl
    intro p hp
    apply abs_le.mpr
    constructor
    · have hn := hl' p hp
      simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib] at hn
      linarith
    · exact hu' p hp

def k1AbsolutePolar : Set (Fin 2 → ℝ) := {z | ∀ p ∈ convexHull ℝ (Set.range stdTriangle),
  |∑ i,z i*(p i-(![1/3,1/3] : Fin 2 → ℝ) i)| ≤ 1}

def k1PolarMatrix : Matrix (Fin 2) (Fin 2) ℝ := ![![-1/3,-1/3],![2/3,-1/3]]

lemma k1_absolute_linear : k1AbsolutePolar=
    (fun z => (0 : Fin 2 → ℝ)+k1PolarMatrix.mulVec z) ⁻¹' k1Hexagon := by
  unfold k1AbsolutePolar
  rw [control_abs_convexHull]
  ext z
  constructor
  · intro hz
    have h0 := abs_le.mp (hz (stdTriangle 0) ⟨0,rfl⟩)
    have h1 := abs_le.mp (hz (stdTriangle 1) ⟨1,rfl⟩)
    have h2 := abs_le.mp (hz (stdTriangle 2) ⟨2,rfl⟩)
    norm_num [stdTriangle,Fin.sum_univ_two] at h0 h1 h2
    change -1 ≤ (0+k1PolarMatrix.mulVec z) 0 ∧ (0+k1PolarMatrix.mulVec z) 0 ≤ 1 ∧
      -1 ≤ (0+k1PolarMatrix.mulVec z) 1 ∧ (0+k1PolarMatrix.mulVec z) 1 ≤ 1 ∧
      -1 ≤ (0+k1PolarMatrix.mulVec z) 0+(0+k1PolarMatrix.mulVec z) 1 ∧
      (0+k1PolarMatrix.mulVec z) 0+(0+k1PolarMatrix.mulVec z) 1 ≤ 1
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [k1PolarMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]
  · intro hz
    change -1 ≤ (0+k1PolarMatrix.mulVec z) 0 ∧ (0+k1PolarMatrix.mulVec z) 0 ≤ 1 ∧
      -1 ≤ (0+k1PolarMatrix.mulVec z) 1 ∧ (0+k1PolarMatrix.mulVec z) 1 ≤ 1 ∧
      -1 ≤ (0+k1PolarMatrix.mulVec z) 0+(0+k1PolarMatrix.mulVec z) 1 ∧
      (0+k1PolarMatrix.mulVec z) 0+(0+k1PolarMatrix.mulVec z) 1 ≤ 1 at hz
    norm_num [k1PolarMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at hz
    rintro p ⟨i,rfl⟩
    fin_cases i <;> norm_num [stdTriangle,Fin.sum_univ_two] <;> apply abs_le.mpr <;>
      constructor <;> linarith [hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2.1,hz.2.2.2.2.2]

lemma k1_exact_absolute_volume : volume k1AbsolutePolar=ENNReal.ofReal 9 := by
  have hdet : k1PolarMatrix.det=1/3 := by rw [Matrix.det_fin_two];norm_num [k1PolarMatrix]
  rw [k1_absolute_linear,dual_volume_affine_preimage k1PolarMatrix 0 (by rw [hdet];norm_num),k1_hex_volume,hdet]
  norm_num

theorem k1_exact_absolute_value : 2*(volume k1AbsolutePolar).toReal=18 := by
  rw [k1_exact_absolute_volume]
  norm_num

lemma k4_affine_square (g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) :
    g (k4Square 3)=g (k4Square 0)+g (k4Square 2)-g (k4Square 1) := by
  let y := ![k4Square 0,k4Square 1,k4Square 2]
  have hD : (homog y).det ≠ 0 := by norm_num [y,k4Square,dual_homog_plane_det]
  have hb (i : Fin 3) : bary y (k4Square 3) i=(![1,-1,1] : Fin 3 → ℝ) i := by
    fin_cases i <;> norm_num [bary,y,k4Square,dual_homog_plane_det,Function.update,Fin.ext_iff]
  have he := dual_affine_bary_sum y hD g (k4Square 3)
  simp_rw [hb] at he
  norm_num [Fin.sum_univ_succ,y] at he
  linarith

lemma k4_beyond_diagonal : BeyondOnly k4Square {0,1,2} {0,2} 3 := by
  classical
  refine ⟨?_,?_,?_⟩
  · refine ⟨by decide,by decide,dualSideAffine (k4Square 2) (k4Square 0),?_,?_⟩
    · intro a ha
      fin_cases a <;> norm_num [Fin.ext_iff] at ha <;> norm_num [k4Square,dual_side_affine_apply,side2]
    · intro a ha hnot
      fin_cases a <;> norm_num [Fin.ext_iff] at ha <;> norm_num [Fin.ext_iff] at hnot <;> norm_num [k4Square,dual_side_affine_apply,side2]
  · intro g hz hp
    have h0 := hz 0 (by simp)
    have h2 := hz 2 (by simp)
    have h1 := hp 1 (by simp) (by simp)
    linarith [k4_affine_square g]
  · intro G hG hne g hz hp
    have hcases : ∀ G : Finset (Fin 4),G ⊆ {0,1,2} → G.card=2 →
        G={0,1} ∨ G={0,2} ∨ G={1,2} := by decide +kernel
    rcases hcases G hG.1 hG.2.1 with h|h|h
    · subst G
      have h0 := hz 0 (by simp)
      have h1 := hz 1 (by simp)
      have h2 := hp 2 (by simp) (by simp)
      linarith [k4_affine_square g]
    · exact False.elim (hne h)
    · subst G
      have h1 := hz 1 (by simp)
      have h2 := hz 2 (by simp)
      have h0 := hp 0 (by simp) (by simp)
      linarith [k4_affine_square g]

lemma k4_stacking : Stacking k4Square Finset.univ (fanTiles 1) := by
  have hb : Stacking k4Square ({0,1,2} : Finset (Fin 4)) {{0,1,2}} := Stacking.simplex (by decide)
  have hs := Stacking.stack hb (F := {0,2}) (p := 3) (by decide) k4_beyond_diagonal
  have hU : insert (3 : Fin 4) ({0,1,2} : Finset (Fin 4))=Finset.univ := by decide
  have hK : insert (insert (3 : Fin 4) {0,2}) ({{0,1,2}} : Finset (Finset (Fin 4)))=fanTiles 1 := by decide +kernel
  rw [hU,hK] at hs
  exact hs

theorem k4_stacking_generic_essential :
    GeneralPosition k4Square ∧ Stacking k4Square Finset.univ (fanTiles 1) ∧
    k4Center ∈ interior (hull k4Square) ∧ dualVolume (hull k4Square) k4Center=16 ∧
    unionForm k4Square (fanTiles 1) k4Center=0 := by
  exact ⟨dual_polygon_generalPosition k4Square k4_retained_hypotheses.1,k4_stacking,
    k4_retained_hypotheses.2.1,k4_exact_values.1,k4_exact_values.2⟩

theorem k4_triangulation_generic_essential :
    IsTriangulation k4Square (fanTiles 1) ∧ k4Center ∈ interior (hull k4Square) ∧
    dualVolume (hull k4Square) k4Center=16 ∧ unionForm k4Square (fanTiles 1) k4Center=0 := by
  exact ⟨dual_fan_triangulation k4Square k4_retained_hypotheses.1,
    k4_retained_hypotheses.2.1,k4_exact_values.1,k4_exact_values.2⟩

theorem k5_unique_failed_support : ∀ (i : Fin 2) (j : Fin 3),
    (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) (Function.update k5U i k5V) (stdTriangle j))).det *
      (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) (Function.update k5U i k5V) k5X)).det < 0 ↔
        i=1 ∧ j=2 := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dual_homog_plane_det,k5U,k5V,k5X,stdTriangle,Fin.snoc,Function.update,Fin.ext_iff]

theorem k6_not_counterclockwise : ¬ ∀ a b c : Fin 4,a < b → b < c → 0<orient k6Bad ![a,b,c] := by
  intro h
  have hn := h 0 1 2 (by decide) (by decide)
  norm_num [dual_orient_plane_tuple,dual_homog_plane_det,k6Bad] at hn

theorem k2_not_interior : (![-1,-1] : Fin 2 → ℝ) ∉ interior (convexHull ℝ (Set.range stdTriangle)) := by
  intro hx
  have h := volume_polarAt_lt_top (Set.range stdTriangle) ![-1,-1] hx
  rw [dual_stdTriangle_exterior_volume] at h
  exact (lt_irrefl ⊤) h

end Laminar.Dual1Controls
