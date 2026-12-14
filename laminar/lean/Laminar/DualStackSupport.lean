/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualPolygonGeometry
import Laminar.StackFacesAffine
import Laminar.StackGeometry
import Laminar.FormsTiles

noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {n k : ℕ}

lemma dual_affine_bary_sum (y : Fin (k+1) → Fin k → ℝ) (hD : (homog y).det ≠ 0)
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (x : Fin k → ℝ) :
    g x=∑ i,bary y x i * g (y i) := by
  have hsum := forms_bary_sum y x hD
  have he := Finset.map_affineCombination (s := Finset.univ) y (bary y x) hsum g
  rw [Finset.affineCombination_eq_linear_combination univ y (bary y x) hsum,
    Finset.affineCombination_eq_linear_combination univ (g ∘ y) (bary y x) hsum] at he
  have hp : (∑ i,bary y x i • y i)=x := forms_bary_point y x hD
  rw [hp] at he
  simpa only [Function.comp_apply,smul_eq_mul] using he

lemma dual_bary_affine_map (y : Fin (k+1) → Fin k → ℝ) (hD : (homog y).det ≠ 0)
    (q : Fin (k+1)) : ∃ f : (Fin k → ℝ) →ᵃ[ℝ] ℝ, ∀ x,f x=bary y x q := by
  have hi := (affineIndependent_iff_homog_det y).mpr hD
  let B : AffineBasis (Fin (k+1)) ℝ (Fin k → ℝ) := ⟨y,hi,by
    apply hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    simp⟩
  refine ⟨B.coord q,?_⟩
  intro x
  rw [dual_affine_bary_sum y hD (B.coord q) x]
  have he (i : Fin (k+1)) : B.coord q (y i)=if i=q then 1 else 0 := by
    change B.coord q (B i)=_
    by_cases h : i=q
    · subst i; simp
    · rw [B.coord_apply_ne (Ne.symm h),if_neg h]
  simp_rw [he]
  simp

lemma dual_beyond_support (X : Config n k) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} {p : Fin n} (hc : k+1 ≤ S.card) (hp : p ∉ S)
    (hb : BeyondOnly X S F p) (y : Fin (k+1) → Fin k → ℝ)
    (hD : (homog y).det ≠ 0) (f : Fin (k+1) → Fin n) (hf : Function.Injective f)
    (hy : y=X ∘ f) (q : Fin (k+1)) (hq : f q=p)
    (hF : ∀ i,i ≠ q → f i ∈ F) (honto : ∀ a ∈ F,∃ i,f i=a) :
    ∀ a ∈ S,bary y (X a) q ≤ 0 ∧ ∀ i,i ≠ q → 0 ≤ bary y (X a) i := by
  classical
  obtain ⟨g,hgz,hgpS⟩ := hb.1.2.2
  have hgv : g (X p)<0 := hb.2.1 g hgz hgpS
  have hgS (a) (ha : a ∈ S) : 0 ≤ g (X a) := by
    by_cases haF : a ∈ F
    · exact (hgz a haF).ge
    · exact (hgpS a ha haF).le
  have hgy (i : Fin (k+1)) (hi : i ≠ q) : g (y i)=0 := by rw [hy]; exact hgz _ (hF i hi)
  have hcoord (z : Fin k → ℝ) : g z=bary y z q*g (X p) := by
    rw [dual_affine_bary_sum y hD g z,Finset.sum_eq_single q]
    · simp [hy,hq]
    · intro i _ hi; rw [hgy i hi,mul_zero]
    · simp
  intro a ha
  constructor
  · have he := hcoord (X a)
    have hn := hgS a ha
    by_contra hnq
    have hpos : 0 < bary y (X a) q := lt_of_not_ge hnq
    have hneg := mul_neg_of_pos_of_neg hpos hgv
    rw [← he] at hneg
    linarith
  · intro i hi
    obtain ⟨b,hbary⟩ := dual_bary_affine_map y hD i
    have hbi : b (X (f i))=1 := by
      rw [show X (f i)=y i by simp [hy],hbary,dual_bary_vertex y hD i i,if_pos rfl]
    have hbF (a : Fin n) (haF : a ∈ F) (hai : a ≠ f i) : b (X a)=0 := by
      obtain ⟨j,hj⟩ := honto a haF
      rw [← hj,show X (f j)=y j by simp [hy],hbary,dual_bary_vertex y hD]
      exact if_neg (fun h => hai (hj.symm.trans (congrArg f h.symm)))
    have hbp : b (X p)=0 := by
      rw [← hq,show X (f q)=y q by simp [hy],hbary,dual_bary_vertex y hD,if_neg hi]
    obtain ⟨r,hrS,hrp⟩ := beyond_neighbor_form X hgp hc hb (hF i hi) g b hgz hgpS hbi hbF
    have hr : 0 < r := by
      change 0 < b (X p)-r*g (X p) at hrp
      rw [hbp] at hrp
      nlinarith
    have hba := hrS a ha
    change 0 ≤ b (X a)-r*g (X a) at hba
    rw [hbary] at hba
    have hn := mul_nonneg hr.le (hgS a ha)
    linarith

lemma dual_volume_beyond (X : Config n k) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} {p : Fin n} (hc : k+1 ≤ S.card) (hp : p ∉ S)
    (hb : BeyondOnly X S F p) (x : Fin k → ℝ) (hgen : Generic X x)
    (hx : x ∈ interior (convexHull ℝ (X '' (S : Set (Fin n))))) :
    dualVolume (convexHull ℝ (X '' ((insert p S : Finset (Fin n)) : Set (Fin n)))) x=
      dualVolume (convexHull ℝ (X '' (S : Set (Fin n)))) x+tileForm X (insert p F) x := by
  classical
  have hpF : p ∉ F := fun h => hp (hb.1.1 h)
  let T := insert p F
  have hTc : T.card=k+1 := by simp [T,hpF,hb.1.2.1]
  let f := T.orderEmbOfFin hTc
  let y := X ∘ f
  have hn : k+1 ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  have hD : (homog y).det ≠ 0 :=
    (generalPosition_iff_orient_ne_zero (by omega) X).mp hgp f f.injective
  obtain ⟨q,hq⟩ : p ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self _ _
  have hF (i : Fin (k+1)) (hi : i ≠ q) : f i ∈ F := by
    have hm := T.orderEmbOfFin_mem hTc i
    have hneq : f i ≠ p := fun he => hi (f.injective (he.trans hq.symm))
    exact (Finset.mem_insert.mp hm).resolve_left hneq
  have honto (a) (ha : a ∈ F) : ∃ i,f i=a := by
    change a ∈ Set.range f
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_of_mem ha
  have hsupport := dual_beyond_support X hgp hc hp hb y hD f f.injective rfl q hq hF honto
  let S' := X '' (S : Set (Fin n))
  have hS (z) (hz : z ∈ S') : bary y z q ≤ 0 ∧ ∀ i,i ≠ q → 0 ≤ bary y z i := by
    obtain ⟨a,ha,rfl⟩ := hz
    exact hsupport a ha
  have hnon (i) : bary y x i ≠ 0 := div_ne_zero (forms_generic_update X x hgen f f.injective i) hD
  have hqx : bary y x q<0 := lt_of_le_of_ne
    (dual_bary_nonpos_hull y hD S' q (fun z hz => (hS z hz).1) x (interior_subset hx)) (hnon q)
  have hix (i) (hi : i ≠ q) : 0 < bary y x i := lt_of_le_of_ne
    (dual_bary_nonneg_hull y hD S' i (fun z hz => (hS z hz).2 i hi) x (interior_subset hx))
    (Ne.symm (hnon i))
  have hyS (i) (hi : i ≠ q) : y i ∈ S' := ⟨f i,hb.1.1 (hF i hi),rfl⟩
  have he := dual_volume_cap S' y x hD q hqx hix hyS hS hx
  have heq : y q=X p := by simp [y,hq]
  rw [heq] at he
  have hset : insert (X p) S'=X '' ((insert p S : Finset (Fin n)) : Set (Fin n)) := by
    dsimp only [S']
    ext z
    simp only [Set.mem_insert_iff,Set.mem_image]
    aesop
  rw [hset] at he
  have ht : tileForm X T x=simplexForm y x := by
    exact forms_tile_ordered X T f hTc (T.orderEmbOfFin_mem hTc) f.strictMono x
  rw [← ht] at he
  exact he

end Laminar
