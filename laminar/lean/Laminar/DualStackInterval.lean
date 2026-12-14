/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualStackLow
import Laminar.StackBasic

noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {n : ℕ}

lemma dual_interval_positive_bary (y : Fin 2 → Fin 1 → ℝ) (hD : (homog y).det ≠ 0)
    (a : Fin 1 → ℝ) (g : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ)
    (hga : g a=0) (hg0 : g (y 0)<0) (hg1 : 0<g (y 1)) : ∀ i,0<bary y a i := by
  have hsum : ∑ i,bary y a i=1 := forms_bary_sum y a hD
  have he := dual_affine_bary_sum y hD g a
  rw [Fin.sum_univ_two] at hsum he
  rw [hga] at he
  have h0 : 0<bary y a 0 := by
    by_contra hn
    have hn0 : bary y a 0 ≤ 0 := le_of_not_gt hn
    have hp1 : 0<bary y a 1 := by linarith
    have h0g := mul_nonneg_of_nonpos_of_nonpos hn0 hg0.le
    have h1g := mul_pos hp1 hg1
    linarith
  have h1 : 0<bary y a 1 := by
    by_contra hn
    have hn1 : bary y a 1 ≤ 0 := le_of_not_gt hn
    have hp0 : 0<bary y a 0 := by linarith
    have h0g := mul_neg_of_pos_of_neg hp0 hg0
    have h1g := mul_nonpos_of_nonpos_of_nonneg hn1 hg1.le
    linarith
  intro i
  fin_cases i
  · exact h0
  · exact h1

lemma dual_interval_support_endpoint (X : Config n 1) (S : Finset (Fin n)) (a b q : Fin n)
    (ha : a ∈ S) (hb : b ∈ S) (hq : q ∈ S) (hF : SupportingIn X S {q})
    (he : convexHull ℝ (X '' (S : Set (Fin n)))=convexHull ℝ (Set.range ![X a,X b])) : q=a ∨ q=b := by
  by_contra hn
  push Not at hn
  obtain ⟨g,hgz,hgp⟩ := hF.2.2
  have hpoint : X q ∈ convexHull ℝ (Set.range ![X a,X b]) := by
    rw [← he]; exact subset_convexHull ℝ _ ⟨q,hq,rfl⟩
  have hsubset : convexHull ℝ (Set.range ![X a,X b]) ⊆ g ⁻¹' Set.Ioi 0 := by
    apply convexHull_min ?_ ((convex_Ioi (0:ℝ)).affine_preimage g)
    rintro z ⟨i,rfl⟩
    fin_cases i
    · exact hgp a ha (by simp [hn.1.symm])
    · exact hgp b hb (by simp [hn.2.symm])
  have hh := hsubset hpoint
  change 0<g (X q) at hh
  rw [hgz q (by simp)] at hh
  exact lt_irrefl 0 hh

lemma dual_pair_labels_injective {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    Function.Injective (![a,b] : Fin 2 → Fin N) := by
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all

lemma dual_pair_form_swap (a b : Fin 1 → ℝ) (x : Fin 1 → ℝ) :
    simplexForm ![a,b] x=simplexForm ![b,a] x := by
  have he : ![b,a]=![a,b] ∘ Equiv.swap (0:Fin 2) 1 := by
    funext i;fin_cases i <;> simp
  rw [he,simplexForm_perm]

lemma dual_interval_attach (X : Config n 1) (hgp : GeneralPosition X)
    {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : Stacking X S K)
    (a b p : Fin n) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hp : p ∉ S)
    (hB : BeyondOnly X S {a} p)
    (hHull : convexHull ℝ (X '' (S : Set (Fin n)))=convexHull ℝ (Set.range ![X a,X b]))
    (hvalue : ∀ x,Generic X x → unionForm X K x=simplexForm ![X a,X b] x) :
    convexHull ℝ (X '' ((insert p S : Finset (Fin n)) : Set (Fin n)))=
      convexHull ℝ (Set.range ![X p,X b]) ∧
    ∀ x,Generic X x → unionForm X (insert (insert p {a}) K) x=simplexForm ![X p,X b] x := by
  classical
  have hpa : p ≠ a := fun he => hp (he.symm ▸ ha)
  have hpb : p ≠ b := fun he => hp (he.symm ▸ hb)
  let f : Fin 2 → Fin n := ![p,b]
  let y := X ∘ f
  have hfi := dual_pair_labels_injective p b hpb
  have hn : 2 ≤ n := by simpa using Fintype.card_le_of_injective f hfi
  have hD : (homog y).det ≠ 0 := (generalPosition_iff_orient_ne_zero hn X).mp hgp f hfi
  obtain ⟨g,hgz,hgS⟩ := hB.1.2.2
  have hga : g (X a)=0 := hgz a (by simp)
  have hgb : 0<g (X b) := hgS b hb (by simp [hab.symm])
  have hgp' : g (X p)<0 := hB.2.1 g hgz hgS
  have hw : ∀ i,0<bary y (X a) i := dual_interval_positive_bary y hD (X a) g hga hgp' hgb
  have hya : X a ∈ convexHull ℝ (Set.range y) := (dual_bary_hull y hD (X a)).mpr (fun i => (hw i).le)
  have he : y=![X p,X b] := by funext i;fin_cases i <;> rfl
  have hOldSub : convexHull ℝ (Set.range ![X a,X b]) ⊆ convexHull ℝ (Set.range y) := by
    apply convexHull_min ?_ (convex_convexHull ℝ _)
    rintro z ⟨i,rfl⟩
    fin_cases i
    · exact hya
    · exact subset_convexHull ℝ _ ⟨1,rfl⟩
  constructor
  · rw [← he]
    apply Set.Subset.antisymm
    · apply convexHull_min ?_ (convex_convexHull ℝ _)
      rintro z ⟨j,hj,rfl⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact subset_convexHull ℝ _ ⟨0,rfl⟩
      · apply hOldSub
        rw [← hHull]
        exact subset_convexHull ℝ _ ⟨j,hj,rfl⟩
    · apply convexHull_mono
      rintro z ⟨i,rfl⟩
      fin_cases i
      · exact ⟨p,by simp,rfl⟩
      · exact ⟨b,Finset.mem_insert_of_mem hb,rfl⟩
  · intro x hx
    have hbase (i) : (homog (Function.update y i x)).det ≠ 0 := forms_generic_update X x hx f hfi i
    have hnotin (i) : f i ≠ a := by fin_cases i <;> simp [f,hpa,hab.symm]
    have hrep (i l : Fin 2) (_ : l ≠ i) :
        (homog (Function.update (Function.update y i (X a)) l x)).det ≠ 0 := by
      dsimp only [y]
      rw [forms_update_comp]
      exact forms_generic_update X x hx (Function.update f i a) (forms_update_label_injective f hfi a hnotin i) l
    have hstar := simplexForm_stellar_interior y (X a) x hD hw hbase hrep
    have h0 : Function.update y 0 (X a)=![X a,X b] := by funext i;fin_cases i <;> simp [y,f]
    have h1 : Function.update y 1 (X a)=![X p,X a] := by funext i;fin_cases i <;> simp [y,f]
    rw [Fin.sum_univ_two,h0,h1,dual_pair_form_swap (X p) (X a) x,he] at hstar
    have htile : tileForm X (insert p {a}) x=simplexForm ![X a,X p] x := by
      have hlabels : X ∘ (![a,p] : Fin 2 → Fin n)=![X a,X p] := by funext i;fin_cases i <;> rfl
      rw [← hlabels]
      apply dual_tile_enumeration X _ (by simp [hpa]) ![a,p] (dual_pair_labels_injective a p hpa.symm)
      intro i;fin_cases i <;> simp
    have hnot : insert p {a} ∉ K := by
      intro hmem
      exact hp (stacking_tile_subset X h _ hmem (by simp))
    rw [unionForm,Finset.sum_insert hnot]
    change tileForm X (insert p {a}) x+unionForm X K x=simplexForm ![X p,X b] x
    rw [htile,hvalue x hx]
    linarith

lemma dual_pair_range_swap (a b : Fin 1 → ℝ) : Set.range ![a,b]=Set.range ![b,a] := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩

lemma dual_stacking_interval_shape (X : Config n 1) (hgp : GeneralPosition X)
    {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : Stacking X S K) :
    ∃ a b : Fin n,a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
      convexHull ℝ (X '' (S : Set (Fin n)))=convexHull ℝ (Set.range ![X a,X b]) ∧
      ∀ x,Generic X x → unionForm X K x=simplexForm ![X a,X b] x := by
  classical
  induction h with
  | @simplex S hc =>
    obtain ⟨a,b,hab,hS⟩ := Finset.card_eq_two.mp hc
    have ha : a ∈ S := by rw [hS];simp
    have hb : b ∈ S := by rw [hS];simp
    refine ⟨a,b,ha,hb,hab,?_,?_⟩
    · congr 1
      ext z
      constructor
      · rintro ⟨j,hj,rfl⟩
        rw [hS] at hj
        simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hj
        rcases hj with rfl|rfl
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
      · rintro ⟨i,rfl⟩
        fin_cases i
        · exact ⟨a,ha,rfl⟩
        · exact ⟨b,hb,rfl⟩
    · intro x _
      rw [unionForm,Finset.sum_singleton]
      have he : X ∘ (![a,b] : Fin 2 → Fin n)=![X a,X b] := by funext i;fin_cases i <;> rfl
      rw [← he]
      exact dual_tile_enumeration X S hc ![a,b] (dual_pair_labels_injective a b hab)
        (by
          intro i
          fin_cases i
          · exact ha
          · exact hb) x
  | @stack S F K p h hp hB ih =>
    obtain ⟨a,b,ha,hb,hab,hHull,hVal⟩ := ih
    obtain ⟨q,hF⟩ := Finset.card_eq_one.mp hB.1.2.1
    rw [hF] at hB ⊢
    have hq : q ∈ S := hB.1.1 (by simp)
    rcases dual_interval_support_endpoint X S a b q ha hb hq hB.1 hHull with hqa|hqb
    · subst q
      obtain ⟨hHullNew,hValNew⟩ := dual_interval_attach X hgp h a b p ha hb hab hp hB hHull hVal
      exact ⟨p,b,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hb,
        (fun he => hp (he.symm ▸ hb)),hHullNew,hValNew⟩
    · subst q
      have hHullSwap : convexHull ℝ (X '' (S : Set (Fin n)))=convexHull ℝ (Set.range ![X b,X a]) := by
        rwa [dual_pair_range_swap (X b) (X a)]
      have hValSwap (x) (hx : Generic X x) : unionForm X K x=simplexForm ![X b,X a] x :=
        (hVal x hx).trans (dual_pair_form_swap (X a) (X b) x)
      obtain ⟨hHullNew,hValNew⟩ := dual_interval_attach X hgp h b a p hb ha hab.symm hp hB hHullSwap hValSwap
      exact ⟨p,a,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem ha,
        (fun he => hp (he.symm ▸ ha)),hHullNew,hValNew⟩

lemma dual_stacking_value_one (X : Config n 1) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (h : Stacking X Finset.univ K) (x : Fin 1 → ℝ)
    (hx : x ∈ interior (hull X)) (hgen : Generic X x) : dualVolume (hull X) x=unionForm X K x := by
  obtain ⟨a,b,ha,hb,hab,hHull,hVal⟩ := dual_stacking_interval_shape X hgp h
  let f : Fin 2 → Fin n := ![a,b]
  have hfi := dual_pair_labels_injective a b hab
  have hn : 2 ≤ n := by simpa using Fintype.card_le_of_injective f hfi
  have he : X ∘ f=![X a,X b] := by funext i;fin_cases i <;> rfl
  have hD : (homog ![X a,X b]).det ≠ 0 := by
    have hd := (generalPosition_iff_orient_ne_zero hn X).mp hgp f hfi
    change (homog (X ∘ f)).det ≠ 0 at hd
    rwa [he] at hd
  have hH : hull X=convexHull ℝ (Set.range ![X a,X b]) := by simpa [hull] using hHull
  rw [hH] at hx ⊢
  exact (dualVolume_simplex _ x hD (dual_bary_pos_of_interior _ hD x hx)).trans (hVal x hgen).symm

end Laminar
