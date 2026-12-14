/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualPolygonSupport
import Laminar.DualRelabel
import Laminar.DualStackSupport
import Laminar.StackFill

noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {n m k : ℕ}

lemma dual_push_form (X : Config n k) (S : Finset (Fin n)) (f : Fin m → Fin n)
    (hS : Set.range f=(S : Set (Fin n))) (G : Finset (Fin m))
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hz : ∀ i ∈ G,g (X (f i))=0)
    (hp : ∀ i,i ∉ G → 0<g (X (f i))) :
    (∀ a ∈ G.image f,g (X a)=0) ∧ ∀ a ∈ S,a ∉ G.image f → 0<g (X a) := by
  constructor
  · rintro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact hz i hi
  · intro a ha hnot
    obtain ⟨i,rfl⟩ : a ∈ Set.range f := hS.symm ▸ ha
    exact hp i (fun hi => hnot (Finset.mem_image.mpr ⟨i,hi,rfl⟩))

lemma dual_polygon_edge_support {m : ℕ} (Y : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3),a < b → b < c → 0<orient Y ![a,b,c]) (i : Fin (m+2)) :
    SupportingIn Y Finset.univ {i.castSucc,i.succ} := by
  refine ⟨Finset.subset_univ _,Finset.card_pair (by intro h;have := congrArg Fin.val h;simp at this),
    dualSideAffine (Y i.castSucc) (Y i.succ),?_,?_⟩
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact dual_side_zero_left _ _
    · exact dual_side_zero_right _ _
  · intro j _ hj
    exact dual_polygon_edge_strict Y hpos i j (fun h => hj (by simp [h])) (fun h => hj (by simp [h]))

lemma dual_polygon_append_positive {m : ℕ} (Y : Config (m+3) 2) (z : Fin 2 → ℝ)
    (hpos : ∀ a b c : Fin (m+3),a < b → b < c → 0<orient Y ![a,b,c])
    (hd : ∀ a b : Fin (m+3),a < b → 0<delta Y z a b) :
    ∀ a b c : Fin (m+4),a < b → b < c →
      0<orient (Fin.snoc (α := fun _ => Fin 2 → ℝ) Y z) ![a,b,c] := by
  intro a b c hab hbc
  have ha : a ≠ Fin.last (m+3) := by intro h;rw [h] at hab;exact (Fin.le_last _).not_gt hab
  have hb : b ≠ Fin.last (m+3) := by intro h;rw [h] at hbc;exact (Fin.le_last _).not_gt hbc
  obtain ⟨a,rfl⟩ := Fin.eq_castSucc_of_ne_last ha
  obtain ⟨b,rfl⟩ := Fin.eq_castSucc_of_ne_last hb
  by_cases hc : c=Fin.last (m+3)
  · rw [hc,← flip_side_orient]
    simpa only [Fin.snoc_castSucc,Fin.snoc_last,flip_side_delta] using hd a b (by simpa using hab)
  · obtain ⟨c,rfl⟩ := Fin.eq_castSucc_of_ne_last hc
    simpa only [dual_orient_plane_tuple,Fin.snoc_castSucc] using
      hpos a b c (by simpa using hab) (by simpa using hbc)

lemma dual_beyond_polygon {m : ℕ} (X : Config n 2) (S F : Finset (Fin n))
    (f : Fin (m+3) → Fin n) (hf : Function.Injective f) (hS : Set.range f=(S : Set (Fin n)))
    (hF : F=({0,Fin.last (m+2)} : Finset (Fin (m+3))).image f)
    (hpos : ∀ a b c : Fin (m+3),a < b → b < c → 0<orient (X ∘ f) ![a,b,c])
    (p : Fin n) (hb : BeyondOnly X S F p) : BeyondLastEdge (X ∘ f) (X p) := by
  classical
  let Y := X ∘ f
  let G : Finset (Fin (m+3)) := {0,Fin.last (m+2)}
  let g := dualSideAffine (Y (Fin.last (m+2))) (Y 0)
  have hgz (i) (hi : i ∈ G) : g (Y i)=0 := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact dual_side_zero_right _ _
    · exact dual_side_zero_left _ _
  have hgp (i) (hi : i ∉ G) : 0<g (Y i) :=
    dual_polygon_wrap_strict Y hpos i (fun h => hi (by simp [G,h])) (fun h => hi (by simp [G,h]))
  obtain ⟨hz,hp⟩ := dual_push_form X S f hS G g hgz hgp
  rw [← hF] at hz hp
  have hgv := hb.2.1 g hz hp
  have hv : 0<side2 (Y 0) (Y (Fin.last (m+2))) (X p) := by
    change dualSideAffine (Y (Fin.last (m+2))) (Y 0) (X p)<0 at hgv
    rw [dual_side_reverse,dual_side_affine_apply] at hgv
    linarith
  constructor
  · intro c hc0 hcl
    exact mul_neg_of_pos_of_neg hv (flip_last_negative Y hpos c hc0 hcl)
  · intro i c hc0 hc1
    let E : Finset (Fin (m+3)) := {i.castSucc,i.succ}
    let H := E.image f
    let e := dualSideAffine (Y i.castSucc) (Y i.succ)
    have hez (j) (hj : j ∈ E) : e (Y j)=0 := by
      simp only [E,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact dual_side_zero_left _ _
      · exact dual_side_zero_right _ _
    have hep (j) (hj : j ∉ E) : 0<e (Y j) :=
      dual_polygon_edge_strict Y hpos i j (fun h => hj (by simp [E,h])) (fun h => hj (by simp [E,h]))
    obtain ⟨hzE,hpE⟩ := dual_push_form X S f hS E e hez hep
    have hH : SupportingIn X S H := by
      refine ⟨?_,?_,e,hzE,hpE⟩
      · rintro a ha
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
        change f j ∈ (S : Set (Fin n))
        rw [← hS]
        exact Set.mem_range_self j
      · rw [Finset.card_image_of_injective _ hf]
        exact (dual_polygon_edge_support Y hpos i).2.1
    have hne : H ≠ F := by
      intro he
      have heG : E=G := Finset.image_injective hf (he.trans hF)
      have hm0 : (0 : Fin (m+3)) ∈ E := heG.symm ▸ (by simp [G])
      have hml : Fin.last (m+2) ∈ E := heG.symm ▸ (by simp [G])
      simp only [E,Finset.mem_insert,Finset.mem_singleton] at hm0 hml
      rcases hm0 with h|h
      · have hv0 := congrArg Fin.val h
        rcases hml with h'|h' <;> have hvl := congrArg Fin.val h' <;>
          simp only [Fin.val_zero,Fin.val_last,Fin.val_castSucc,Fin.val_succ] at hv0 hvl <;> omega
      · have hv0 := congrArg Fin.val h
        simp only [Fin.val_zero,Fin.val_succ] at hv0
        omega
    have hev := hb.2.2 H hH hne e hzE hpE
    rw [dual_side_affine_apply] at hev
    exact mul_pos hev (flip_edge_positive Y hpos i c hc0 hc1)

lemma dual_ccw_wrap_facet {m : ℕ} (X : Config n 2) (S F : Finset (Fin n))
    (f : Fin (m+3) → Fin n) (hf : Function.Injective f) (hS : Set.range f=(S : Set (Fin n)))
    (hpos : ∀ a b c : Fin (m+3),a < b → b < c → 0<orient (X ∘ f) ![a,b,c])
    (hF : SupportingIn X S F) :
    ∃ e : Fin (m+3) → Fin n,Function.Injective e ∧ Set.range e=(S : Set (Fin n)) ∧
      F=({0,Fin.last (m+2)} : Finset (Fin (m+3))).image e ∧
      ∀ a b c : Fin (m+3),a < b → b < c → 0<orient (X ∘ e) ![a,b,c] := by
  classical
  let G := Finset.univ.filter fun i : Fin (m+3) => f i ∈ F
  have hImage : G.image f=F := by
    ext a
    constructor
    · rintro ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hi).2
    · intro ha
      obtain ⟨i,rfl⟩ : a ∈ Set.range f := by rw [hS];exact hF.1 ha
      exact Finset.mem_image.mpr ⟨i,by simp [G,ha],rfl⟩
  have hG : SupportingIn (X ∘ f) Finset.univ G := by
    refine ⟨Finset.subset_univ _,?_,?_⟩
    · have hc := congrArg Finset.card hImage
      rw [Finset.card_image_of_injective _ hf] at hc
      exact hc.trans hF.2.1
    · obtain ⟨g,hz,hp⟩ := hF.2.2
      refine ⟨g,?_,?_⟩
      · intro i hi;exact hz _ (Finset.mem_filter.mp hi).2
      · intro i _ hi
        apply hp
        · change f i ∈ (S : Set (Fin n));rw [← hS];exact Set.mem_range_self i
        · intro h;exact hi (by simp [G,h])
  obtain ⟨σ,hGσ,hposσ⟩ := dual_supporting_rotation (X ∘ f) hpos G hG
  refine ⟨f ∘ σ,hf.comp σ.injective,(σ.surjective.range_comp f).trans hS,?_,?_⟩
  · rw [← hImage,hGσ]
    simp
  · simpa only [Function.comp_assoc] using hposσ

lemma dual_three_ccw (Y : Config 3 2) (hD : 0<(homog Y).det) :
    ∀ a b c : Fin 3,a < b → b < c → 0<orient Y ![a,b,c] := by
  have hid : (![0,1,2] : Fin 3 → Fin 3)=id := by funext i;fin_cases i <;> rfl
  intro a b c hab hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num at hab <;> norm_num at hbc
  change 0<orient Y ![0,1,2]
  rw [orient,hid,Function.comp_id]
  exact hD

lemma dual_stacking_ccw (X : Config n 2) (hgp : GeneralPosition X)
    {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : Stacking X S K) :
    ∃ m,∃ f : Fin (m+3) → Fin n,Function.Injective f ∧ Set.range f=(S : Set (Fin n)) ∧
      ∀ a b c : Fin (m+3),a < b → b < c → 0<orient (X ∘ f) ![a,b,c] := by
  classical
  induction h with
  | @simplex S hc =>
    let f := S.orderEmbOfFin hc
    have hfi := f.injective
    have hn : 3 ≤ n := by simpa using Fintype.card_le_of_injective f hfi
    have hD : (homog (X ∘ f)).det ≠ 0 := (generalPosition_iff_orient_ne_zero hn X).mp hgp f hfi
    have hRange : Set.range f=(S : Set (Fin n)) := Finset.range_orderEmbOfFin S hc
    rcases lt_or_gt_of_ne hD with hd|hd
    · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      have hnew : 0<(homog (X ∘ (f ∘ σ))).det := by
        have he : X ∘ (f ∘ σ)=![X (f 0),X (f 2),X (f 1)] := by
          funext i;fin_cases i <;> simp [σ,Equiv.swap_apply_def,Fin.ext_iff]
        have hold : ![X (f 0),X (f 1),X (f 2)]=X ∘ f := by funext i;fin_cases i <;> rfl
        rw [he,dual_plane_swap,hold]
        linarith
      exact ⟨0,f ∘ σ,hfi.comp σ.injective,(σ.surjective.range_comp f).trans hRange,dual_three_ccw _ hnew⟩
    · exact ⟨0,f,hfi,hRange,dual_three_ccw _ hd⟩
  | @stack S F K p h hp hB ih =>
    obtain ⟨m,f,hf,hS,hpos⟩ := ih
    obtain ⟨e,he,hRange,hF,hposE⟩ := dual_ccw_wrap_facet X S F f hf hS hpos hB.1
    have hBeyond := dual_beyond_polygon X S F e he hRange hF hposE p hB
    have hd := (delta_pos_iff (X ∘ e) hposE (X p)).mpr hBeyond
    let fnew := Fin.snoc (α := fun _ => Fin n) e p
    have hfnew : Function.Injective fnew := Fin.snoc_injective_of_injective he (by rwa [hRange])
    have hRangeNew : Set.range fnew=((insert p S : Finset (Fin n)) : Set (Fin n)) := by
      simp [fnew,hRange]
    have hPoints : X ∘ fnew=Fin.snoc (α := fun _ => Fin 2 → ℝ) (X ∘ e) (X p) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [fnew]
    refine ⟨m+1,fnew,hfnew,hRangeNew,?_⟩
    rw [hPoints]
    exact dual_polygon_append_positive (X ∘ e) (X p) hposE hd

lemma dual_stacking_value_two (X : Config n 2) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (h : Stacking X Finset.univ K) (x : Fin 2 → ℝ)
    (hx : x ∈ interior (hull X)) (hgen : Generic X x) : dualVolume (hull X) x=unionForm X K x := by
  classical
  obtain ⟨m,f,hf,hRange,hpos⟩ := dual_stacking_ccw X hgp h
  have hsurj : Function.Surjective f := by
    intro a
    have ha : a ∈ Set.range f := by rw [hRange];simp
    exact ha
  let e : Fin (m+3) ≃ Fin n := Equiv.ofBijective f ⟨hf,hsurj⟩
  obtain ⟨Sp,ht,hFill⟩ := stacking_fill X hgp h
  have hTri : IsTriangulation X K := ⟨stacking_tile_card X h,hFill,
    fun a ha b hb hab => tiling_laminar X ht a ha b hb hab⟩
  let U := K.image (Finset.image e.symm)
  have hU : IsTriangulation (X ∘ e) U := dual_triangulation_relabel X e K hTri
  have hHull : hull (X ∘ e)=hull X := by unfold hull;rw [e.surjective.range_comp X]
  have hxY : x ∈ interior (hull (X ∘ e)) := by rw [hHull];exact hx
  have hgenY : Generic (X ∘ e) x := by
    intro s hs
    simpa only [Function.comp_assoc] using hgen (e ∘ s) (e.injective.comp hs)
  have he := dualVolume_polygon_triangulation (X ∘ e) hpos U hU x hxY hgenY
  rw [hHull,dual_union_relabel X e K (stacking_tile_card X h) x] at he
  exact he

end Laminar
