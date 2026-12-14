/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualRelabel
import Laminar.DualStackSupport

noncomputable section
open Finset
namespace Laminar
variable {n k : ℕ}

lemma dual_simplex_tile_value (X : Config n k) (hgp : GeneralPosition X)
    (S : Finset (Fin n)) (hc : S.card=k+1) (x : Fin k → ℝ)
    (hx : x ∈ interior (convexHull ℝ (X '' (S : Set (Fin n))))) :
    dualVolume (convexHull ℝ (X '' (S : Set (Fin n)))) x=tileForm X S x := by
  let f := S.orderEmbOfFin hc
  have hn : k+1 ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  have hD : (homog (X ∘ f)).det ≠ 0 := (generalPosition_iff_orient_ne_zero hn X).mp hgp f f.injective
  have he : Set.range (X ∘ f)=X '' (S : Set (Fin n)) := by rw [Set.range_comp]; simp [f]
  rw [tileForm,dif_pos hc,← he]
  exact dualVolume_simplex _ x hD (dual_bary_pos_of_interior _ hD x (he.symm ▸ hx))

lemma dual_stacking_zero_shape (X : Config n 0) {S : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} (h : Stacking X S K) : S.card=1 ∧ K={S} := by
  induction h with
  | simplex hc => exact ⟨hc,rfl⟩
  | @stack S F K p h hp hb ih =>
    have hF : F=∅ := Finset.card_eq_zero.mp hb.1.2.1
    let g : (Fin 0 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 1
    have hz (a) (ha : a ∈ F) : g (X a)=0 := by rw [hF] at ha; exact False.elim (Finset.notMem_empty _ ha)
    have hg (a) (_ : a ∈ S) (_ : a ∉ F) : 0<g (X a) := by change 0<(1:ℝ); norm_num
    have hh := hb.2.1 g hz hg
    norm_num [g] at hh

lemma dual_stacking_value_zero (X : Config n 0) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (h : Stacking X Finset.univ K) (x : Fin 0 → ℝ)
    (hx : x ∈ interior (hull X)) : dualVolume (hull X) x=unionForm X K x := by
  obtain ⟨hc,hK⟩ := dual_stacking_zero_shape X h
  rw [hK,unionForm,Finset.sum_singleton]
  have he : convexHull ℝ (X '' ((Finset.univ : Finset (Fin n)) : Set (Fin n)))=hull X := by simp [hull]
  rw [← he] at hx ⊢
  exact dual_simplex_tile_value X hgp Finset.univ hc x hx

end Laminar
