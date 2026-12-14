/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskOrderCorners
import Laminar.FormsCramer

noncomputable section
namespace Laminar
open scoped Matrix

lemma disk_independent_of_form {A B C : Fin 3 → ℝ} (hAB : A ≠ B)
    (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hA : g A = 0) (hB : g B = 0) (hC : g C ≠ 0) :
    AffineIndependent ℝ ![A,B,C] := by
  let Z := (affineSpan ℝ ({0} : Set ℝ)).comap g
  apply affineIndependent_of_ne_of_mem_of_mem_of_notMem (s := Z) hAB
  · simpa [Z] using hA
  · simpa [Z] using hB
  · simpa [Z] using hC

lemma disk_det_ne_of_plane {A B C P : Fin 3 → ℝ} (hi : AffineIndependent ℝ ![A,B,C])
    (h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hA : h A = 0) (hB : h B = 0) (hC : h C = 0)
    (hP : h P ≠ 0) : (homog ![A,B,C,P]).det ≠ 0 := by
  let y := ![A,B,C,P]
  let e : {j : Fin 4 // j ≠ 3} ↪ Fin 3 :=
    ⟨fun j => ⟨j.1.val,by have := j.2; omega⟩,fun j k hjk => by
      apply Subtype.ext; apply Fin.ext; exact congrArg (fun z : Fin 3 => z.val) hjk⟩
  have hi' : AffineIndependent ℝ (fun j : {j : Fin 4 // j ≠ 3} => y j.1) := by
    convert hi.comp_embedding e using 1
    funext j
    obtain ⟨j,hj⟩ := j
    fin_cases j <;> first | rfl | exact False.elim (hj rfl)
  apply (affineIndependent_iff_homog_det _).mp
  apply hi'.affineIndependent_of_notMem_span
  intro hm
  let Z := (affineSpan ℝ ({0} : Set ℝ)).comap h
  have hsub : affineSpan ℝ (y '' {j | j ≠ (3 : Fin 4)}) ≤ Z := by
    apply affineSpan_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    fin_cases j <;> simp_all [Z,y]
  exact hP (by simpa [Z,y] using hsub hm)

lemma disk_plane_coordinates {A B C P : Fin 3 → ℝ}
    (hd : (homog ![A,B,C,P]).det ≠ 0)
    (h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hA : h A = 0) (hB : h B = 0) (hC : h C = 0)
    (hP : h P ≠ 0) {q : Fin 3 → ℝ} (hq : h q = 0) :
    ∃ x y : ℝ, q = A + x • (B - A) + y • (C - A) := by
  let v := ![A,B,C,P]
  let w : Fin 4 → ℝ := fun i => (homog (Function.update v i q)).det / (homog v).det
  have hw : ∑ i, w i = 1 := forms_bary_sum v q hd
  have hv : ∑ i, w i • v i = q := forms_bary_point v q hd
  have hh := section_map_sum Finset.univ w v h (by simpa using hw)
  rw [hv,hq] at hh
  have hwP : w 3 = 0 := by
    have hmul : 0 = w 3 * h P := by simpa [v,Fin.sum_univ_succ,hA,hB,hC] using hh
    exact (mul_eq_zero.mp hmul.symm).resolve_right hP
  have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_succ,hwP,add_assoc] using hw
  refine ⟨w 1,w 2,?_⟩
  ext j
  have hvj := congrFun hv j
  simp [v,Fin.sum_univ_succ,hwP] at hvj
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  nlinarith [congrArg (fun t : ℝ => t * A j) hsum]

lemma disk_form_coordinates (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (A B C : Fin 3 → ℝ) (x y : ℝ) :
    g (A + x • (B - A) + y • (C - A)) =
      g A + x * (g B - g A) + y * (g C - g A) := by
  have hh := section_map_sum (Finset.univ : Finset (Fin 3)) ![1-x-y,x,y] ![A,B,C] g (by simp [Fin.sum_univ_succ])
  have hp : ∑ i : Fin 3, (![1-x-y,x,y] i) • (![A,B,C] i) = A + x • (B-A) + y • (C-A) := by
    ext j; simp [Fin.sum_univ_succ]; ring
  simp [hp,Fin.sum_univ_succ] at hh
  linear_combination hh

 def diskArea (u v w : Fin 2 → ℝ) : ℝ :=
  (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)

lemma disk_area_cyclic (u v w : Fin 2 → ℝ) : diskArea u v w = diskArea v w u := by
  unfold diskArea; ring

lemma disk_area_support {u v z w : Fin 2 → ℝ} (huv : u ≠ v) (a b d : ℝ)
    (hu : a * u 0 + b * u 1 + d = 0) (hv : a * v 0 + b * v 1 + d = 0)
    (hz : 0 < a * z 0 + b * z 1 + d) (hw : 0 < a * w 0 + b * w 1 + d) :
    0 < diskArea u v z * diskArea u v w := by
  have hfinish {r t : ℝ} (hrt : 0 < r^2 * t) : 0 < t := by
    by_contra ht
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (le_of_not_gt ht))) hrt
  by_cases hdx : v 0 - u 0 ≠ 0
  · have hid (q : Fin 2 → ℝ) : b * diskArea u v q = (v 0-u 0) * (a*q 0+b*q 1+d) := by
      unfold diskArea
      linear_combination (q 0-v 0)*hu - (q 0-u 0)*hv
    apply hfinish (r := b)
    calc
      0 < (v 0-u 0)^2 * ((a*z 0+b*z 1+d)*(a*w 0+b*w 1+d)) :=
        mul_pos (sq_pos_of_ne_zero hdx) (mul_pos hz hw)
      _ = b^2 * (diskArea u v z * diskArea u v w) := by
        calc
          _ = ((v 0-u 0)*(a*z 0+b*z 1+d))*((v 0-u 0)*(a*w 0+b*w 1+d)) := by ring
          _ = (b*diskArea u v z)*(b*diskArea u v w) := by rw [hid,hid]
          _ = _ := by ring
  · push_neg at hdx
    have hdy : v 1 - u 1 ≠ 0 := by
      intro hh
      apply huv
      ext i; fin_cases i <;> dsimp <;> linarith
    have hid (q : Fin 2 → ℝ) : a * diskArea u v q = -(v 1-u 1) * (a*q 0+b*q 1+d) := by
      unfold diskArea
      linear_combination (q 1-u 1)*hv + (v 1-q 1)*hu
    apply hfinish (r := a)
    calc
      0 < (v 1-u 1)^2 * ((a*z 0+b*z 1+d)*(a*w 0+b*w 1+d)) :=
        mul_pos (sq_pos_of_ne_zero hdy) (mul_pos hz hw)
      _ = a^2 * (diskArea u v z * diskArea u v w) := by
        calc
          _ = (-(v 1-u 1)*(a*z 0+b*z 1+d))*(-(v 1-u 1)*(a*w 0+b*w 1+d)) := by ring
          _ = (a*diskArea u v z)*(a*diskArea u v w) := by rw [hid,hid]
          _ = _ := by ring

lemma disk_coordinates_det (A B C P : Fin 3 → ℝ) (u v w : Fin 2 → ℝ) :
    (homog ![A+u 0 • (B-A)+u 1 • (C-A),
      A+v 0 • (B-A)+v 1 • (C-A),A+w 0 • (B-A)+w 1 • (C-A),P]).det =
      diskArea u v w * (homog ![A,B,C,P]).det := by
  let R : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![1-u 0-u 1,u 0,u 1,0],![1-v 0-v 1,v 0,v 1,0],
      ![1-w 0-w 1,w 0,w 1,0],![0,0,0,1]]
  have hm : homog ![A+u 0 • (B-A)+u 1 • (C-A),
      A+v 0 • (B-A)+v 1 • (C-A),A+w 0 • (B-A)+w 1 • (C-A),P] =
      R * homog ![A,B,C,P] := by
    ext i j
    simp only [Matrix.mul_apply]
    refine Fin.cases ?_ (fun k => ?_) j <;> fin_cases i <;>
      simp [R,homog,Fin.sum_univ_succ] <;> ring
  rw [hm,Matrix.det_mul]
  congr 1
  have hrow (j : Fin 4) : R 3 j = if j = 3 then 1 else 0 := by fin_cases j <;> rfl
  have hminor : R.submatrix (Fin.succAbove 3) (Fin.succAbove 3) =
      ![![1-u 0-u 1,u 0,u 1],![1-v 0-v 1,v 0,v 1],![1-w 0-w 1,w 0,w 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row R 3,Finset.sum_eq_single 3]
  · rw [hrow,if_pos rfl,hminor]
    norm_num
    change (Matrix.of ![![1-u 0-u 1,u 0,u 1],![1-v 0-v 1,v 0,v 1],
      ![1-w 0-w 1,w 0,w 1]]).det = diskArea u v w
    rw [Matrix.det_fin_three]
    simp [diskArea]
    <;> ring
  · intro j hj hne
    rw [hrow,if_neg hne]; ring
  · simp

end Laminar
