/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualStackSupport
import Laminar.StackCriterion
import Laminar.StackFill
import Laminar.FlipCell
import Laminar.DualInteriorBary

noncomputable section
open Finset
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

/-- A filled cell with a nonempty split tree has a leaf other than any chosen root tile. -/
lemma dual_fill_leaf_away (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))} (hr : SepReached X C inh)
    (ht : Tiling X C inh T Sp) (hf : Fills X C T) (hcard : ∀ t ∈ T,k+1 ≤ t.card)
    (hSp : Sp.Nonempty) (q : Finset (Fin n)) (hq : q ∈ T) :
    ∃ t ∈ T,t ≠ q ∧ ∃ σ ∈ Sp,σ ⊆ t ∧ ∀ δ ∈ Sp,δ ⊆ t → δ=σ := by
  classical
  have hsum : ∑ t ∈ T,(Sp.filter fun σ => σ ⊆ t).card=2*Sp.card := by
    calc
      _ = ∑ σ ∈ Sp,(T.filter fun t => σ ⊆ t).card := by
        simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
        rw [Finset.sum_comm]
      _ = ∑ σ ∈ Sp,2 := Finset.sum_congr rfl
        (fun σ hσ => fill_split_incidence_card X hk hgp hr ht hf hcard hσ)
      _ = _ := by simp [Nat.mul_comm]
  have hcount := separatorTiling_card X hk hgp
    (fill_separatorTiling X hk hgp (sepReached_reached X hr) ht hf)
  obtain ⟨t,htm,htq,hle⟩ : ∃ t ∈ T,t ≠ q ∧ (Sp.filter fun σ => σ ⊆ t).card ≤ 1 := by
    by_contra! hn
    obtain ⟨σ,hσ,hσq⟩ := tiling_tile_incident X ht hSp hq
    have hdq : 1 ≤ (Sp.filter fun σ => σ ⊆ q).card :=
      Finset.card_pos.mpr ⟨σ,Finset.mem_filter.mpr ⟨hσ,hσq⟩⟩
    have hother : ∑ t ∈ T.erase q,2 ≤ ∑ t ∈ T.erase q,(Sp.filter fun σ => σ ⊆ t).card :=
      Finset.sum_le_sum fun t ht => by
        obtain ⟨htq,htT⟩ := Finset.mem_erase.mp ht
        have := hn t htT htq
        omega
    have hs := Finset.add_sum_erase T (fun t => (Sp.filter fun σ => σ ⊆ t).card) hq
    have hc := Finset.card_erase_add_one hq
    simp only [Finset.sum_const,smul_eq_mul] at hother
    omega
  obtain ⟨σ,hσ,hσt⟩ := tiling_tile_incident X ht hSp htm
  exact ⟨t,htm,htq,σ,hσ,hσt,fun δ hδ hδt =>
    Finset.card_le_one.mp hle δ (Finset.mem_filter.mpr ⟨hδ,hδt⟩) σ (Finset.mem_filter.mpr ⟨hσ,hσt⟩)⟩

lemma dual_fill_unique_cell (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp U Su : Finset (Finset (Fin n))} (hr : SepReached X C inh)
    (ht : Tiling X C inh T Sp) (hf : Fills X C T) (hu : Tiling X C inh U Su) (hfu : Fills X C U) : T=U := by
  have hT := fill_separatorTiling X hk hgp (sepReached_reached X hr) ht hf
  have hU := fill_separatorTiling X hk hgp (sepReached_reached X hr) hu hfu
  apply Finset.Subset.antisymm
  · intro t htm
    obtain ⟨inhT,hpt⟩ := separatorTiling_tile_piece X hr hT t htm
    exact separatorTiling_piece_mem X hk hgp hr hU hpt (tiling_tile_subset X ht t htm)
  · intro u hum
    obtain ⟨inhU,hpu⟩ := separatorTiling_tile_piece X hr hU u hum
    exact separatorTiling_piece_mem X hk hgp hr hT hpu (tiling_tile_subset X hu u hum)

lemma dual_tile_interior {X : Config n k} (hgp : GeneralPosition X) (t : Finset (Fin n))
    (ht : t.card=k+1) (x : Fin k → ℝ) (hgen : Generic X x)
    (hx : x ∈ convexHull ℝ (X '' (t : Set (Fin n)))) :
    x ∈ interior (convexHull ℝ (X '' (t : Set (Fin n)))) := by
  let f := t.orderEmbOfFin ht
  have hn : k+1 ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  have hD : (homog (X ∘ f)).det ≠ 0 :=
    (generalPosition_iff_orient_ne_zero (by omega) X).mp hgp f f.injective
  have he : Set.range (X ∘ f)=X '' (t : Set (Fin n)) := by rw [Set.range_comp]; simp [f]
  rw [← he] at hx ⊢
  apply dual_simplex_interior _ x hD
  have hn := (dual_bary_hull _ hD x).mp hx
  intro i
  exact lt_of_le_of_ne (hn i) (Ne.symm (div_ne_zero (forms_generic_update X x hgen f f.injective i) hD))

lemma dual_simplex_child_value (X : Config n k) (hgp : GeneralPosition X)
    {C F : Finset (Fin n)} {inh U V Su Sv : Finset (Finset (Fin n))}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X C inh F g) (hs : SeparatingIn X C F)
    (hu : Tiling X (childPts X C F g) (childInh X C inh F g) U Su)
    (hc : (childPts X C F g).card=k+1) (t : Finset (Fin n)) (htU : t ∈ U)
    (hv : Tiling X (childPts X C F (-g)) (childInh X C inh F (-g)) V Sv)
    (x : Fin k → ℝ) (hgen : Generic X x)
    (hx : x ∈ interior (convexHull ℝ (X '' ((childPts X C F (-g) : Finset (Fin n)) : Set (Fin n)))))
    (hvalue : dualVolume (convexHull ℝ (X '' ((childPts X C F (-g) : Finset (Fin n)) : Set (Fin n)))) x=
      unionForm X V x) :
    dualVolume (convexHull ℝ (X '' (C : Set (Fin n)))) x=unionForm X (U ∪ V) x := by
  classical
  have hterm : Terminal X (childPts X C F g) (childInh X C inh F g) :=
    terminal_of_card_le X _ (by omega)
  have hU := (flip_tiling_terminal X hu hterm).1
  have ht : t=childPts X C F g := Finset.mem_singleton.mp (hU ▸ htU)
  obtain ⟨p,hp,hpg⟩ := hw.2.2.2.1
  have hpF : p ∉ F := fun hh => hpg.ne' (hw.2.2.1 p hh)
  have hpos : childPts X C F g=insert p F := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · exact Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,hpg⟩)) Finset.subset_union_right
    · rw [hc,Finset.card_insert_of_notMem hpF,hw.2.1]
  have hpneg : p ∉ childPts X C F (-g) := by
    intro hh
    have := ((childPts_mem_iff X hgp (splitWitness_neg X hw) p).mp hh).2
    change 0 ≤ -g (X p) at this
    linarith
  have hC : C=insert p (childPts X C F (-g)) := by
    apply Finset.Subset.antisymm
    · intro a ha
      by_cases hg : 0 ≤ g (X a)
      · have hm := (childPts_mem_iff X hgp hw a).mpr ⟨ha,hg⟩
        rw [hpos] at hm
        rcases Finset.mem_insert.mp hm with rfl|hm
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hm)
      · exact Finset.mem_insert_of_mem ((childPts_mem_iff X hgp (splitWitness_neg X hw) a).mpr
          ⟨ha,by change 0 ≤ -g (X a); linarith⟩)
    · exact Finset.insert_subset hp (childPts_subset X (splitWitness_neg X hw))
  have hcap := dual_volume_beyond X hgp (child_card_lower X (splitWitness_neg X hw)) hpneg
    (separator_cap_beyond X hgp hw hs hp hpg) x hgen hx
  rw [← hC,hvalue] at hcap
  have htV : t ∉ V := by
    intro htm
    have htpos := tiling_tile_subset X hu t htU
    have htneg := tiling_tile_subset X hv t htm
    have hc' := Finset.card_le_card (subset_both_children X htpos htneg)
    rw [ht,hc,hw.2.1] at hc'
    omega
  rw [hU,Finset.singleton_union,unionForm,Finset.sum_insert (by simpa [ht] using htV)]
  rw [hpos]
  exact hcap.trans (add_comm _ _)

/-- The filled-cell formula with a retained interior root, in dimensions at least three. -/
lemma dual_fill_value_rooted (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (hr : SepReached X C inh) (ht : Tiling X C inh T Sp) (hf : Fills X C T)
    (hcard : ∀ t ∈ T,t.card=k+1) (q : Finset (Fin n)) (hq : q ∈ T)
    (x : Fin k → ℝ) (hgen : Generic X x)
    (hx : x ∈ interior (convexHull ℝ (X '' (q : Set (Fin n))))) :
    dualVolume (convexHull ℝ (X '' (C : Set (Fin n)))) x=unionForm X T x := by
  classical
  induction C using Finset.strongInductionOn generalizing inh T Sp q with
  | _ C ih =>
    by_cases hSp : Sp=∅
    · have hT := tiling_empty_splits X ht hSp
      have hqC : q=C := Finset.mem_singleton.mp (hT ▸ hq)
      have hCc := hcard q hq
      rw [hqC] at hCc hx
      let f := C.orderEmbOfFin hCc
      have hn : k+1 ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
      have hD : (homog (X ∘ f)).det ≠ 0 :=
        (generalPosition_iff_orient_ne_zero hn X).mp hgp f f.injective
      have he : Set.range (X ∘ f)=X '' (C : Set (Fin n)) := by rw [Set.range_comp]; simp [f]
      rw [hT,unionForm,Finset.sum_singleton]
      rw [forms_tile_ordered X C f hCc (C.orderEmbOfFin_mem hCc) f.strictMono x,← he]
      apply dualVolume_simplex _ x hD
      exact dual_bary_pos_of_interior _ hD x (he.symm ▸ hx)
    obtain ⟨t,htm,htq,σ,hσ,hσt,huniq⟩ := dual_fill_leaf_away X hk hgp hr ht hf
      (fun t ht => (hcard t ht).ge) (Finset.nonempty_iff_ne_empty.mpr hSp) q hq
    have hs := fill_split_separating_cell X (by omega) hgp ht hf σ hσ
    obtain ⟨g,U,V,Su,Sv,hw,hu,hv,hfill⟩ := fill_any_first_split X hk hgp hr ⟨T,Sp,ht,hf⟩ hs
    have he : T=U ∪ V := dual_fill_unique_cell X hk hgp hr ht hf (Tiling.split hw hu hv) hfill
    obtain ⟨hfu,hfv⟩ := fills_children X hw hu hv hfill
    have hcu : ∀ u ∈ U,u.card=k+1 := fun u hum => hcard u (he.symm ▸ Finset.mem_union_left V hum)
    have hcv : ∀ v ∈ V,v.card=k+1 := fun v hvm => hcard v (he.symm ▸ Finset.mem_union_right U hvm)
    have htnew : t ∈ U ∪ V := he ▸ htm
    have hqnew : q ∈ U ∪ V := he ▸ hq
    rcases Finset.mem_union.mp htnew with htU|htV
    · have hcU := fill_leaf_child_card X hk hgp hr ht hf hs hw hu hfu htU (hcard t htm) huniq
      have hU := (flip_tiling_terminal X hu (terminal_of_card_le X _ (by omega))).1
      have htEq : t=childPts X C σ g := Finset.mem_singleton.mp (hU ▸ htU)
      have hqV : q ∈ V := by
        rcases Finset.mem_union.mp hqnew with hqU|hqV
        · have hqEq := Finset.mem_singleton.mp (hU ▸ hqU)
          exact False.elim (htq (htEq.trans hqEq.symm))
        · exact hqV
      have hxV := interior_mono (convexHull_mono (Set.image_mono
        (show (q : Set (Fin n)) ⊆ (childPts X C σ (-g) : Set (Fin n)) from
          tiling_tile_subset X hv q hqV))) hx
      have hvalue := ih _ (childPts_ssubset X (splitWitness_neg X hw))
        (SepReached.split hr hs (splitWitness_neg X hw)) hv hfv hcv q hqV hx
      have hc := dual_simplex_child_value X hgp hw hs hu hcU t htU hv x hgen hxV hvalue
      rwa [← he] at hc
    · have hcV := fill_leaf_child_card X hk hgp hr ht hf hs (splitWitness_neg X hw) hv hfv htV (hcard t htm) huniq
      have hV := (flip_tiling_terminal X hv (terminal_of_card_le X _ (by omega))).1
      have htEq : t=childPts X C σ (-g) := Finset.mem_singleton.mp (hV ▸ htV)
      have hqU : q ∈ U := by
        rcases Finset.mem_union.mp hqnew with hqU|hqV
        · exact hqU
        · have hqEq := Finset.mem_singleton.mp (hV ▸ hqV)
          exact False.elim (htq (htEq.trans hqEq.symm))
      have hxU := interior_mono (convexHull_mono (Set.image_mono
        (show (q : Set (Fin n)) ⊆ (childPts X C σ g : Set (Fin n)) from
          tiling_tile_subset X hu q hqU))) hx
      have hvalue := ih _ (childPts_ssubset X hw)
        (SepReached.split hr hs hw) hu hfu hcu q hqU hx
      have hu' : Tiling X (childPts X C σ (- -g)) (childInh X C inh σ (- -g)) U Su := by
        simpa only [neg_neg] using hu
      have hxU' : x ∈ interior (convexHull ℝ (X '' ((childPts X C σ (- -g) : Finset (Fin n)) : Set (Fin n)))) := by
        simpa only [neg_neg] using hxU
      have hv' : dualVolume (convexHull ℝ (X '' ((childPts X C σ (- -g) : Finset (Fin n)) : Set (Fin n)))) x=unionForm X U x := by
        simpa only [neg_neg] using hvalue
      have hc := dual_simplex_child_value X hgp (splitWitness_neg X hw) hs hv hcV t htV hu' x hgen hxU' hv'
      rwa [Finset.union_comm,← he] at hc

lemma dual_stacking_value_high (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (h : Stacking X Finset.univ K) (x : Fin k → ℝ)
    (hx : x ∈ interior (hull X)) (hgen : Generic X x) : dualVolume (hull X) x=unionForm X K x := by
  obtain ⟨Sp,ht,hf⟩ := stacking_fill X hgp h
  have hxc : x ∈ convexHull ℝ (X '' ((Finset.univ : Finset (Fin n)) : Set (Fin n))) := by
    simpa [hull] using interior_subset hx
  rw [← hf] at hxc
  obtain ⟨q,hq,hqx⟩ := Set.mem_iUnion₂.mp hxc
  have hqint := dual_tile_interior hgp q (stacking_tile_card X h q hq) x hgen hqx
  have he := dual_fill_value_rooted X hk hgp SepReached.root ht hf (stacking_tile_card X h) q hq x hgen hqint
  simpa [hull] using he

end Laminar
