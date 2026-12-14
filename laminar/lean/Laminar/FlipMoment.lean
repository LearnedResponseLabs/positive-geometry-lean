/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipDefs
import Laminar.PositiveFill

noncomputable section
open scoped Matrix
namespace Laminar
variable {n : ℕ}

/-- The accepted Vandermonde argument for `moment6_positive`, with arbitrary ordered parameters. -/
lemma flip_moment_positive (t : Fin n → ℝ) (ht : StrictMono t) : AllPositive (momentCurve t) := by
  intro s hs
  have hm : homog (momentCurve t ∘ s) = Matrix.vandermonde (fun i => t (s i)) := by
    ext i j
    fin_cases j <;> simp [homog,momentCurve,Matrix.vandermonde,Function.comp_def]
  unfold orient
  rw [hm,Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  exact sub_pos.mpr (ht (hs (Finset.mem_Ioi.mp hj)))

def flip_liftCoeffs (v : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![v 0*v 1*v 2 + v 0*v 1*v 3 + v 0*v 2*v 3 + v 1*v 2*v 3,
    -(v 0*v 1 + v 0*v 2 + v 0*v 3 + v 1*v 2 + v 1*v 3 + v 2*v 3),
    v 0+v 1+v 2+v 3]

def flip_liftConst (v : Fin 4 → ℝ) : ℝ := -(v 0*v 1*v 2*v 3)

lemma flip_lift_product (v : Fin 4 → ℝ) (r : ℝ) :
    r^4 - (flip_liftCoeffs v ⬝ᵥ ![r,r^2,r^3] + flip_liftConst v) =
      ∏ i : Fin 4, (r-v i) := by
  simp [flip_liftCoeffs,flip_liftConst,dotProduct,Fin.sum_univ_succ,Fin.prod_univ_succ]
  ring

lemma flip_lift_factor (t : Fin n → ℝ) (ht : StrictMono t) (S : Finset (Fin n)) (hS : S.card = 4)
    (a : Fin 3 → ℝ) (b : ℝ) (he : ∀ s ∈ S, a ⬝ᵥ momentCurve t s + b = t s^4) :
    ∀ j : Fin n, t j^4 - (a ⬝ᵥ momentCurve t j+b) =
      ∏ i : Fin 4, (t j-t (S.orderEmbOfFin hS i)) := by
  classical
  let v : Fin 4 → ℝ := fun i => t (S.orderEmbOfFin hS i)
  let f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
    (dotProductBilin ℝ ℝ a).toAffineMap + AffineMap.const ℝ _ b
  let g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
    (dotProductBilin ℝ ℝ (flip_liftCoeffs v)).toAffineMap + AffineMap.const ℝ _ (flip_liftConst v)
  have hn : 4 ≤ n := by
    have := Finset.card_le_univ S
    simpa [hS] using this
  have hgp := allPositive_gp (momentCurve t) hn (flip_moment_positive t ht)
  have hfg : f = g := by
    apply AffineMap.ext_on (gp_span (momentCurve t) hgp S (by omega))
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨i,rfl⟩ : s ∈ Set.range (S.orderEmbOfFin hS) := by
      rw [Finset.range_orderEmbOfFin]; exact hs
    have hp := flip_lift_product v (v i)
    have hz : ∏ j : Fin 4, (v i-v j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hz] at hp
    change a ⬝ᵥ momentCurve t (S.orderEmbOfFin hS i) + b =
      flip_liftCoeffs v ⬝ᵥ momentCurve t (S.orderEmbOfFin hS i) + flip_liftConst v
    rw [he _ (S.orderEmbOfFin_mem hS i)]
    change v i^4 = flip_liftCoeffs v ⬝ᵥ ![v i,v i^2,v i^3] + flip_liftConst v
    linarith
  intro j
  have hh := congrArg (fun q : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ => q (momentCurve t j)) hfg
  change a ⬝ᵥ momentCurve t j+b =
    flip_liftCoeffs v ⬝ᵥ momentCurve t j+flip_liftConst v at hh
  rw [hh]
  exact flip_lift_product v (t j)

lemma flip_four_product_negative (a b c d r : ℝ) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : r ≠ a) (hb : r ≠ b) (hc : r ≠ c) (hd : r ≠ d) :
    (r-a)*(r-b)*(r-c)*(r-d) < 0 ↔ (a < r ∧ r < b) ∨ (c < r ∧ r < d) := by
  simp only [mul_neg_iff,mul_pos_iff,sub_pos,sub_neg]
  grind

lemma flip_upper_intervals (t : Fin n → ℝ) (ht : StrictMono t) (S : Finset (Fin n)) (hS : S.card = 4)
    (hup : S ∈ upperLiftCells (momentCurve t) (fun i => t i^4)) :
    ∀ j ∉ S, ((S.orderEmbOfFin hS 0 < j ∧ j < S.orderEmbOfFin hS 1) ∨
      (S.orderEmbOfFin hS 2 < j ∧ j < S.orderEmbOfFin hS 3)) := by
  classical
  obtain ⟨_,a,b,he,hu⟩ := (Finset.mem_filter.mp hup).2
  intro j hj
  have hp := flip_lift_factor t ht S hS a b he j
  have hprod : ∏ i : Fin 4, (t j-t (S.orderEmbOfFin hS i)) < 0 := by
    rw [← hp]; exact sub_neg.mpr (hu j hj)
  have hne (i : Fin 4) : t j ≠ t (S.orderEmbOfFin hS i) := by
    intro he
    exact hj (ht.injective he ▸ S.orderEmbOfFin_mem hS i)
  have hij (i l : Fin 4) (hil : i < l) :
      t (S.orderEmbOfFin hS i) < t (S.orderEmbOfFin hS l) := ht ((S.orderEmbOfFin hS).strictMono hil)
  have hh := (flip_four_product_negative _ _ _ _ _ (hij 0 1 (by decide))
    (hij 1 2 (by decide)) (hij 2 3 (by decide)) (hne 0) (hne 1) (hne 2) (hne 3)).mp
      (by simpa [Fin.prod_univ_succ,mul_assoc] using hprod)
  simpa only [ht.lt_iff_lt] using hh

lemma flip_four_set (S : Finset (Fin n)) (hS : S.card = 4) :
    S = {S.orderEmbOfFin hS 0,S.orderEmbOfFin hS 1,S.orderEmbOfFin hS 2,S.orderEmbOfFin hS 3} := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨i,rfl⟩ : s ∈ Set.range (S.orderEmbOfFin hS) := by
      rw [Finset.range_orderEmbOfFin]; exact hs
    fin_cases i <;> simp
  · intro hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> exact S.orderEmbOfFin_mem hS _

lemma flip_interval_shape {m : ℕ} (S : Finset (Fin (m+4))) (hS : S.card = 4)
    (hi : ∀ j ∉ S, (S.orderEmbOfFin hS 0 < j ∧ j < S.orderEmbOfFin hS 1) ∨
      (S.orderEmbOfFin hS 2 < j ∧ j < S.orderEmbOfFin hS 3)) :
    S ∈ positiveTiles m := by
  classical
  let e := S.orderEmbOfFin hS
  have h01 : (e 0).val < (e 1).val := e.strictMono (by decide : (0 : Fin 4) < 1)
  have h12 : (e 1).val < (e 2).val := e.strictMono (by decide : (1 : Fin 4) < 2)
  have h23 : (e 2).val < (e 3).val := e.strictMono (by decide : (2 : Fin 4) < 3)
  have hfour : S = {e 0,e 1,e 2,e 3} := flip_four_set S hS
  have h0 : e 0 = 0 := by
    by_contra hn
    have h0n : (e 0).val ≠ 0 := fun he => hn (Fin.ext he)
    have hz : (0 : Fin (m+4)) ∉ S := by
      rw [hfour]
      simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,Fin.val_zero]
      omega
    have hh := hi 0 hz
    change ((e 0).val < 0 ∧ 0 < (e 1).val) ∨ ((e 2).val < 0 ∧ 0 < (e 3).val) at hh
    omega
  have h3 : e 3 = Fin.last (m+3) := by
    by_contra hn
    have h3n : (e 3).val ≠ m+3 := fun he => hn (Fin.ext he)
    have hz : Fin.last (m+3) ∉ S := by
      rw [hfour]
      simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,Fin.val_last]
      have := (e 3).isLt
      omega
    have hh := hi (Fin.last (m+3)) hz
    change ((e 0).val < m+3 ∧ m+3 < (e 1).val) ∨
      ((e 2).val < m+3 ∧ m+3 < (e 3).val) at hh
    have h1b := (e 1).isLt
    have h3b := (e 3).isLt
    omega
  have hnext : (e 2).val = (e 1).val+1 := by
    by_contra hn
    let j : Fin (m+4) := ⟨(e 1).val+1, by have := (e 2).isLt; omega⟩
    have hj : j ∉ S := by
      rw [hfour]
      simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
      dsimp only [j]
      omega
    have hh := hi j hj
    change ((e 0).val < (e 1).val+1 ∧ (e 1).val+1 < (e 1).val) ∨
      ((e 2).val < (e 1).val+1 ∧ (e 1).val+1 < (e 3).val) at hh
    omega
  let j : Fin (m+1) := ⟨(e 1).val-1, by
    have h3v := congrArg Fin.val h3
    simp only [Fin.val_last] at h3v
    omega⟩
  apply Finset.mem_image.mpr
  refine ⟨j,Finset.mem_univ _,?_⟩
  rw [hfour,h0,h3]
  have he1 : (⟨(j:ℕ)+1,by have := j.isLt; omega⟩ : Fin (m+4)) = e 1 := by
    apply Fin.ext; dsimp [j]; omega
  have he2 : (⟨(j:ℕ)+2,by have := j.isLt; omega⟩ : Fin (m+4)) = e 2 := by
    apply Fin.ext; dsimp [j]; omega
  rw [he1,he2]

lemma flip_positive_upper {m : ℕ} (t : Fin (m+4) → ℝ) (ht : StrictMono t)
    (j : Fin (m+1)) :
    positiveTile m j ∈ upperLiftCells (momentCurve t) (fun i => t i^4) := by
  classical
  let b : Fin (m+4) := ⟨(j:ℕ)+1,by omega⟩
  let c : Fin (m+4) := ⟨(j:ℕ)+2,by omega⟩
  let d : Fin (m+4) := Fin.last (m+3)
  let v : Fin 4 → ℝ := ![t 0,t b,t c,t d]
  have hb : (0 : Fin (m+4)) < b := by change 0 < (j:ℕ)+1; omega
  have hbc : b < c := by change (j:ℕ)+1 < (j:ℕ)+2; omega
  have hcd : c < d := by change (j:ℕ)+2 < m+3; omega
  have hcard : (positiveTile m j).card = 4 := by
    change ({0,b,c,d} : Finset (Fin (m+4))).card = 4
    simp [hb.ne,hbc.ne,hcd.ne,(hb.trans hbc).ne,(hb.trans (hbc.trans hcd)).ne,
      (hbc.trans hcd).ne]
  simp only [upperLiftCells,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨hcard,flip_liftCoeffs v,flip_liftConst v,?_,?_⟩
  · intro s hs
    have hp := flip_lift_product v (t s)
    have hz : ∏ i : Fin 4, (t s-v i) = 0 := by
      simp only [positiveTile,Finset.mem_insert,Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;>
        simp [v,b,c,d,Fin.prod_univ_succ]
    rw [hz] at hp
    change flip_liftCoeffs v ⬝ᵥ ![t s,t s^2,t s^3] + flip_liftConst v = t s^4
    linarith
  · intro s hs
    have hnot : s ≠ 0 ∧ s ≠ b ∧ s ≠ c ∧ s ≠ d := by
      simpa [positiveTile,b,c,d] using hs
    have hsb : (0 < s ∧ s < b) ∨ (c < s ∧ s < d) := by
      have hs0 : s.val ≠ 0 := fun he => hnot.1 (Fin.ext he)
      have hsb : s.val ≠ j.val+1 := fun he => hnot.2.1 (Fin.ext he)
      have hsc : s.val ≠ j.val+2 := fun he => hnot.2.2.1 (Fin.ext he)
      have hsd : s.val ≠ m+3 := fun he => hnot.2.2.2 (Fin.ext he)
      change (0 < s.val ∧ s.val < j.val+1) ∨ (j.val+2 < s.val ∧ s.val < m+3)
      omega
    have hp : (t s-t 0)*(t s-t b)*(t s-t c)*(t s-t d) < 0 :=
      (flip_four_product_negative _ _ _ _ _ (ht hb) (ht hbc) (ht hcd)
        (fun h => hnot.1 (ht.injective h)) (fun h => hnot.2.1 (ht.injective h))
        (fun h => hnot.2.2.1 (ht.injective h)) (fun h => hnot.2.2.2 (ht.injective h))).mpr
          (by simpa only [ht.lt_iff_lt] using hsb)
    have hh : t s^4 - (flip_liftCoeffs v ⬝ᵥ ![t s,t s^2,t s^3]+flip_liftConst v) =
        (t s-t 0)*(t s-t b)*(t s-t c)*(t s-t d) := by
      simpa [v,Fin.prod_univ_succ,mul_assoc] using flip_lift_product v (t s)
    change t s^4 < flip_liftCoeffs v ⬝ᵥ ![t s,t s^2,t s^3]+flip_liftConst v
    linarith only [hh,hp]

theorem moment_upperLift_eq {m : ℕ} (t : Fin (m + 4) → ℝ) (ht : StrictMono t) :
    upperLiftCells (momentCurve t) (fun i => t i ^ 4) = positiveTiles m := by
  classical
  ext S
  constructor
  · intro hS
    have hc := (Finset.mem_filter.mp hS).2.1
    exact flip_interval_shape S hc (flip_upper_intervals t ht S hc hS)
  · intro hS
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hS
    exact flip_positive_upper t ht j

theorem moment_fill {m : ℕ} (t : Fin (m + 4) → ℝ) (ht : StrictMono t) :
    (∃ Sp, Tiling (momentCurve t) Finset.univ ∅ (upperLiftCells (momentCurve t) fun i => t i ^ 4) Sp ∧
        IsTriangulation (momentCurve t) (upperLiftCells (momentCurve t) fun i => t i ^ 4)) ∧
      ∀ T Sp : Finset (Finset (Fin (m + 4))), Tiling (momentCurve t) Finset.univ ∅ T Sp →
        IsTriangulation (momentCurve t) T → T = upperLiftCells (momentCurve t) fun i => t i ^ 4 := by
  rw [moment_upperLift_eq t ht]
  have hp := flip_moment_positive t ht
  obtain ⟨⟨Sp,hT,hfill⟩,huniq⟩ := positive_fill _ hp
  refine ⟨⟨Sp,hT,?_,hfill,tiling_laminar _ hT⟩,?_⟩
  · exact stacking_tile_card _ (positive_stacking _ hp)
  · intro T Sp hT htri
    exact huniq T Sp hT htri.2.1

end Laminar
