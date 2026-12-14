/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskOrderPolygon

noncomputable section
namespace Laminar

lemma disk_ordered_plane_minors {m : ℕ} (q : Fin (m+3) → Fin 3 → ℝ)
    (hq : Function.Injective q) (h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hz : ∀ i, h (q i) = 0)
    (hs : ∀ i, ∃ g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ,
      g (q i) = 0 ∧ g (q (finRotate (m+3) i)) = 0 ∧
      ∀ j, j ≠ i → j ≠ finRotate (m+3) i → 0 < g (q j))
    (P : Fin 3 → ℝ) (hP : h P ≠ 0)
    (i j k i' j' k' : Fin (m+3)) (hij : i < j) (hjk : j < k)
    (hij' : i' < j') (hjk' : j' < k') :
    0 < (homog ![q i,q j,q k,P]).det * (homog ![q i',q j',q k',P]).det := by
  let z : Fin (m+3) := Fin.last (m+2)
  have hv1 : ((1 : Fin (m+3)) : ℕ) = 1 := by
    change 1 % (m+3) = 1; rw [Nat.mod_eq_of_lt (by omega : 1 < m+3)]
  have hv2 : ((2 : Fin (m+3)) : ℕ) = 2 := by
    change 2 % (m+3) = 2; rw [Nat.mod_eq_of_lt (by omega : 2 < m+3)]
  have hz0 : z ≠ 0 := by intro hh; have := congrArg Fin.val hh; dsimp [z] at this; omega
  have hz1 : z ≠ 1 := by
    intro hh
    have hh' := congrArg Fin.val hh
    change m+2 = ((1 : Fin (m+3)) : ℕ) at hh'
    rw [hv1] at hh'; omega
  have h10 : (1 : Fin (m+3)) ≠ 0 := by intro hh; have := congrArg Fin.val hh; simp only [Fin.val_zero] at this; omega
  have hn0 : finRotate (m+3) 0 = 1 := finRotate_apply_zero
  have hnz : finRotate (m+3) z = 0 := finRotate_last
  obtain ⟨g,gA,gB,gpos⟩ := hs 0
  rw [hn0] at gB gpos
  obtain ⟨f,fC,fA,fpos⟩ := hs z
  rw [hnz] at fA fpos
  have gC : 0 < g (q z) := gpos z hz0 hz1
  have fB : 0 < f (q 1) := fpos 1 hz1.symm h10
  have hAB : q 0 ≠ q 1 := fun hh => h10 (hq hh).symm
  have hdet := disk_det_ne_of_plane (disk_independent_of_form hAB g gA gB (ne_of_gt gC))
    h (hz 0) (hz 1) (hz z) hP
  let v : Fin (m+3) → Fin 2 → ℝ := fun t => ![f (q t)/f (q 1),g (q t)/g (q z)]
  have hcoord (t : Fin (m+3)) : q t = q 0 + v t 0 • (q 1-q 0) + v t 1 • (q z-q 0) := by
    obtain ⟨x,y,ht⟩ := disk_plane_coordinates hdet h (hz 0) (hz 1) (hz z) hP (hz t)
    have hg : g (q t) = y*g (q z) := by rw [ht,disk_form_coordinates,gA,gB]; ring
    have hf : f (q t) = x*f (q 1) := by rw [ht,disk_form_coordinates,fA,fC]; ring
    have hx : f (q t)/f (q 1) = x := (div_eq_iff (ne_of_gt fB)).mpr hf
    have hy : g (q t)/g (q z) = y := (div_eq_iff (ne_of_gt gC)).mpr hg
    simpa only [v,Matrix.cons_val_zero,Matrix.cons_val_one,hx,hy] using ht
  have hv0 : v 0 = 0 := by ext t; fin_cases t <;> simp [v,gA,fA]
  have hvone : v 1 = ![1,0] := by ext t; fin_cases t <;> simp [v,gB,ne_of_gt fB]
  have hvinj : Function.Injective v := by
    intro a b hab
    apply hq
    rw [hcoord a,hcoord b,hab]
  have hmass : ∀ t, t ≠ 0 → 0 < v t 0 + v t 1 := by
    intro t ht
    have hfx : 0 ≤ f (q t) := by
      by_cases htz : t = z
      · rw [htz,fC]
      · exact (fpos t htz ht).le
    by_cases ht1 : t = 1
    · subst t; simp [hvone]
    have hgy := gpos t ht ht1
    exact add_pos_of_nonneg_of_pos (div_nonneg hfx fB.le) (div_pos hgy gC)
  have hbase : 0 < diskArea (v 0) (v 1) (v 2) := by
    have h20 : (2 : Fin (m+3)) ≠ 0 := by intro hh; have := congrArg Fin.val hh; simp only [Fin.val_zero] at this; omega
    have h21 : (2 : Fin (m+3)) ≠ 1 := by intro hh; have := congrArg Fin.val hh; omega
    rw [hv0,hvone]
    simp only [diskArea,Pi.zero_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      sub_zero,one_mul,zero_mul]
    change 0 < g (q 2) / g (q z)
    exact div_pos (gpos 2 h20 h21) gC
  have hforms : ∀ t, ∃ a b d : ℝ,
      a*v t 0+b*v t 1+d=0 ∧
      a*v (finRotate (m+3) t) 0+b*v (finRotate (m+3) t) 1+d=0 ∧
      ∀ s, s ≠ t → s ≠ finRotate (m+3) t → 0<a*v s 0+b*v s 1+d := by
    intro t
    obtain ⟨r,hr,hrn,hrp⟩ := hs t
    have heq (s : Fin (m+3)) :
        (r (q 1)-r (q 0))*v s 0+(r (q z)-r (q 0))*v s 1+r (q 0) = r (q s) := by
      conv_rhs => rw [hcoord s,disk_form_coordinates]
      ring
    refine ⟨r (q 1)-r (q 0),r (q z)-r (q 0),r (q 0),?_,?_,?_⟩
    · rw [heq,hr]
    · rw [heq,hrn]
    · intro s hst hsn; rw [heq]; exact hrp s hst hsn
  have hsides : ∀ t s u, s ≠ t → s ≠ finRotate (m+3) t →
      u ≠ t → u ≠ finRotate (m+3) t →
      0 < diskArea (v t) (v (finRotate (m+3) t)) (v s) *
        diskArea (v t) (v (finRotate (m+3) t)) (v u) := by
    intro t s u hst hsn hut hun
    obtain ⟨a,b,d,ht,hn,hpos⟩ := hforms t
    have htn : t ≠ finRotate (m+3) t := by
      intro hh
      have hh' := congrArg Fin.val hh
      rw [coe_finRotate] at hh'
      split_ifs at hh' with he
      · have := congrArg Fin.val he; simp only [Fin.val_last] at this; omega
      · omega
    exact disk_area_support (fun hh => htn (hvinj hh)) a b d ht hn
      (hpos s hst hsn) (hpos u hut hun)
  have hrad := disk_radial_areas v hv0 hmass (disk_adjacent_areas v hbase hsides)
  have hall := disk_all_areas v hv0 hrad hforms
  have hd (a b c : Fin (m+3)) : (homog ![q a,q b,q c,P]).det =
      diskArea (v a) (v b) (v c) * (homog ![q 0,q 1,q z,P]).det := by
    conv_lhs => rw [hcoord a,hcoord b,hcoord c]
    exact disk_coordinates_det _ _ _ _ _ _ _
  rw [hd i j k,hd i' j' k']
  have hp := mul_pos (mul_pos (hall i j k hij hjk) (hall i' j' k' hij' hjk'))
    (sq_pos_of_ne_zero hdet)
  nlinarith

lemma disk_ordered_plane_minors_any {M : ℕ} (hlen : 3 ≤ M) (q : Fin M → Fin 3 → ℝ)
    (hq : Function.Injective q) (h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hz : ∀ i, h (q i) = 0)
    (hs : ∀ i, ∃ g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ,
      g (q i) = 0 ∧ g (q (finRotate M i)) = 0 ∧
      ∀ j, j ≠ i → j ≠ finRotate M i → 0 < g (q j))
    (P : Fin 3 → ℝ) (hP : h P ≠ 0)
    (i j k i' j' k' : Fin M) (hij : i < j) (hjk : j < k)
    (hij' : i' < j') (hjk' : j' < k') :
    0 < (homog ![q i,q j,q k,P]).det * (homog ![q i',q j',q k',P]).det := by
  obtain ⟨m,hm⟩ : ∃ m, M = m+3 := ⟨M-3,by omega⟩
  subst M
  exact disk_ordered_plane_minors q hq h hz hs P hP i j k i' j' k' hij hjk hij' hjk'

end Laminar
