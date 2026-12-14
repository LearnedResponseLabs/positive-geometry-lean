/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualPolygonFrame
import Laminar.FlipPositive

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

lemma dual_polygon_generalPosition {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3), a < b → b < c → 0 < orient X ![a,b,c]) : GeneralPosition X := by
  classical
  intro r hr
  obtain ⟨u,hru,_,hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ r) hr
    (by simpa using (show 3 ≤ m+3 by omega) : 3 ≤ (Finset.univ : Finset (Fin (m+3))).card)
  let e := u.orderIsoOfFin hu
  have hD : (homog (X ∘ u.orderEmbOfFin hu)).det ≠ 0 := by
    have h := hpos _ _ _ ((u.orderEmbOfFin hu).strictMono (by decide : (0:Fin 3)<1))
      ((u.orderEmbOfFin hu).strictMono (by decide : (1:Fin 3)<2))
    rw [dual_orient_plane_tuple] at h
    have he : X ∘ u.orderEmbOfFin hu =
        ![X (u.orderEmbOfFin hu 0),X (u.orderEmbOfFin hu 1),X (u.orderEmbOfFin hu 2)] := by
      ext i j; fin_cases i <;> rfl
    rw [he]
    exact h.ne'
  have hi := (affineIndependent_iff_homog_det (X ∘ u.orderEmbOfFin hu)).mpr hD
  have hiu : AffineIndependent ℝ (fun i : u => X i) := (affineIndependent_equiv e.toEquiv).mp hi
  exact hiu.comp_embedding (⟨fun i : r => ⟨i.val,hru i.property⟩,
    fun i j hij => Subtype.ext (congrArg (fun x : u => x.val) hij)⟩ : r ↪ u)

def dualSideAffine (a b : Fin 2 → ℝ) : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (Fin 2 → ℝ) ((b 1-a 1)*a 0-(b 0-a 0)*a 1) +
    ((-(b 1-a 1)) • (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) +
      (b 0-a 0) • (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)).toAffineMap

lemma dual_side_affine_apply (a b z : Fin 2 → ℝ) : dualSideAffine a b z=side2 a b z := by
  simp [dualSideAffine,side2]
  ring

lemma dual_side_zero_left (a b : Fin 2 → ℝ) : dualSideAffine a b a=0 := by
  rw [dual_side_affine_apply]
  simp [side2]

lemma dual_side_zero_right (a b : Fin 2 → ℝ) : dualSideAffine a b b=0 := by
  rw [dual_side_affine_apply]
  unfold side2
  ring

lemma dual_side_reverse (a b z : Fin 2 → ℝ) : dualSideAffine a b z= -dualSideAffine b a z := by
  rw [dual_side_affine_apply,dual_side_affine_apply]
  unfold side2
  ring

lemma dual_polygon_edge_strict {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3), a < b → b < c → 0 < orient X ![a,b,c])
    (i : Fin (m+2)) (j : Fin (m+3)) (h0 : j ≠ i.castSucc) (h1 : j ≠ i.succ) :
    0 < dualSideAffine (X i.castSucc) (X i.succ) (X j) := by
  rw [dual_side_affine_apply]
  exact flip_edge_positive X hpos i j h0 h1

lemma dual_polygon_edge_nonneg {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3), a < b → b < c → 0 < orient X ![a,b,c])
    (i : Fin (m+2)) (j : Fin (m+3)) : 0 ≤ dualSideAffine (X i.castSucc) (X i.succ) (X j) := by
  by_cases h0 : j=i.castSucc
  · rw [h0,dual_side_zero_left]
  by_cases h1 : j=i.succ
  · rw [h1,dual_side_zero_right]
  exact (dual_polygon_edge_strict X hpos i j h0 h1).le

lemma dual_polygon_wrap_strict {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3), a < b → b < c → 0 < orient X ![a,b,c])
    (j : Fin (m+3)) (hl : j ≠ Fin.last (m+2)) (h0 : j ≠ 0) :
    0 < dualSideAffine (X (Fin.last (m+2))) (X 0) (X j) := by
  rw [dual_side_reverse,dual_side_affine_apply]
  exact neg_pos.mpr (flip_last_negative X hpos j h0 hl)

lemma dual_polygon_wrap_nonneg {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3), a < b → b < c → 0 < orient X ![a,b,c])
    (j : Fin (m+3)) : 0 ≤ dualSideAffine (X (Fin.last (m+2))) (X 0) (X j) := by
  by_cases h0 : j=0
  · rw [h0,dual_side_zero_right]
  by_cases hl : j=Fin.last (m+2)
  · rw [hl,dual_side_zero_left]
  exact (dual_polygon_wrap_strict X hpos j hl h0).le

lemma dual_exposing_two {n : ℕ} (X : Config n 2) (i a b : Fin n) (hab : a ≠ b)
    (f g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) (hfi : f (X i)=0) (hgi : g (X i)=0)
    (hfn : ∀ j, 0 ≤ f (X j)) (hgn : ∀ j, 0 ≤ g (X j))
    (hfs : ∀ j, j ≠ a → j ≠ i → 0 < f (X j))
    (hgs : ∀ j, j ≠ i → j ≠ b → 0 < g (X j)) :
    ∃ h : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ, h (X i)=0 ∧ ∀ j, j ≠ i → 0 < h (X j) := by
  refine ⟨f+g,by simp [hfi,hgi],?_⟩
  intro j hji
  change 0 < f (X j)+g (X j)
  by_cases hja : j=a
  · have hjb : j ≠ b := by intro h; exact hab (hja.symm.trans h)
    exact add_pos_of_nonneg_of_pos (hfn j) (hgs j hji hjb)
  · exact add_pos_of_pos_of_nonneg (hfs j hja hji) (hgn j)

lemma dual_polygon_convexPosition {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3), a < b → b < c → 0 < orient X ![a,b,c]) : ConvexPosition X := by
  have hexpose (i : Fin (m+3)) : ∃ h : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ,
      h (X i)=0 ∧ ∀ j, j ≠ i → 0 < h (X j) := by
    by_cases hi0 : i=0
    · subst i
      apply dual_exposing_two X 0 (Fin.last (m+2)) ((0:Fin (m+2)).succ)
        (by intro he; have h := congrArg Fin.val he; simp at h <;> omega)
        (dualSideAffine (X (Fin.last (m+2))) (X 0))
        (dualSideAffine (X (0:Fin (m+2)).castSucc) (X (0:Fin (m+2)).succ))
      · exact dual_side_zero_right _ _
      · simpa using dual_side_zero_left (X (0:Fin (m+2)).castSucc) (X (0:Fin (m+2)).succ)
      · exact dual_polygon_wrap_nonneg X hpos
      · exact dual_polygon_edge_nonneg X hpos 0
      · exact dual_polygon_wrap_strict X hpos
      · simpa using dual_polygon_edge_strict X hpos 0
    by_cases hil : i=Fin.last (m+2)
    · subst i
      apply dual_exposing_two X (Fin.last (m+2)) (Fin.last (m+1)).castSucc 0
        (by intro he; have h := congrArg Fin.val he; simp at h)
        (dualSideAffine (X (Fin.last (m+1)).castSucc) (X (Fin.last (m+1)).succ))
        (dualSideAffine (X (Fin.last (m+2))) (X 0))
      · simpa using dual_side_zero_right (X (Fin.last (m+1)).castSucc) (X (Fin.last (m+1)).succ)
      · exact dual_side_zero_left _ _
      · exact dual_polygon_edge_nonneg X hpos (Fin.last (m+1))
      · exact dual_polygon_wrap_nonneg X hpos
      · simpa using dual_polygon_edge_strict X hpos (Fin.last (m+1))
      · exact dual_polygon_wrap_strict X hpos
    obtain ⟨r,rfl⟩ := Fin.exists_succ_eq.mpr hi0
    obtain ⟨s,hs⟩ := Fin.eq_castSucc_of_ne_last hil
    have he : s.castSucc=r.succ := by first | exact hs | exact hs.symm
    have hab : r.castSucc ≠ s.succ := by
      have h1 := (show r.castSucc < r.succ from Fin.castSucc_lt_succ)
      have h2 := (show s.castSucc < s.succ from Fin.castSucc_lt_succ)
      rw [he] at h2
      exact (h1.trans h2).ne
    apply dual_exposing_two X r.succ r.castSucc s.succ hab
      (dualSideAffine (X r.castSucc) (X r.succ)) (dualSideAffine (X s.castSucc) (X s.succ))
    · exact dual_side_zero_right _ _
    · rw [← he]; exact dual_side_zero_left _ _
    · exact dual_polygon_edge_nonneg X hpos r
    · exact dual_polygon_edge_nonneg X hpos s
    · exact dual_polygon_edge_strict X hpos r
    · simpa only [he] using dual_polygon_edge_strict X hpos s
  intro i hi
  obtain ⟨g,hgi,hg⟩ := hexpose i
  have h : convexHull ℝ (X '' {j | j ≠ i}) ⊆ g ⁻¹' Set.Ioi 0 := by
    apply convexHull_min ?_ ((convex_Ioi (0:ℝ)).affine_preimage g)
    rintro p ⟨j,hj,rfl⟩
    exact hg j hj
  have hh := h hi
  change 0 < g (X i) at hh
  rw [hgi] at hh
  exact lt_irrefl 0 hh

end Laminar
