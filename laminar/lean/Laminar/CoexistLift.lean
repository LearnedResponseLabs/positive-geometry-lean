/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistLiftSigns

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}
set_option maxHeartbeats 1000000

lemma coexist_update_continuousOn (γ : ℝ → Config n 3) (p : Fin n)
    (b : ℝ → Fin 3 → ℝ) {T : Set ℝ} (hg : ContinuousOn γ T) (hb : ContinuousOn b T) :
    ContinuousOn (fun t => Function.update (γ t) p (b t)) T := by
  apply continuousOn_pi.mpr
  intro i
  by_cases hi : i = p
  · subst i
    simpa only [Function.update_self] using hb
  · simpa [hi, Function.comp_def] using (continuous_apply i).comp_continuousOn hg

/-- Uniformly lift an arbitrary continuous path preserving the earlier fill.
The path may have other coplanar quadruples. -/
lemma coexist_lift_path {S F U : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p w : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    (hU : U ∈ K) (hFU : F ⊆ U) (hw : w ∈ U) (hwF : w ∉ F)
    (X : Config n 3) (hX : GeneralPosition X)
    (hs : Stacking X (insert p S) (insert (insert p F) K))
    (γ : ℝ → Config n 3) (hc : ContinuousOn γ (Set.Icc 0 1))
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, CoexistPartial S K X (γ t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u, 0 < u → u ≤ ε → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      CoexistPartial (insert p S) (insert (insert p F) K) X
        (coexistLift γ p (fun t => coexistBary F (γ t)) (fun t => γ t w) u t) := by
  let J : Finset (Fin 4 → Fin n) := Finset.univ.filter (CoexistRequired (insert p S) (insert (insert p F) K))
  let A (q : Fin 4 → Fin n) (t : ℝ) := orient X q * orient (Function.update (γ t) p (coexistBary F (γ t))) q
  let B (q : Fin 4 → Fin n) (t : ℝ) := orient X q *
    (orient (Function.update (γ t) p (coexistBary F (γ t))) q - orient (Function.update (γ t) p (γ t w)) q)
  have hbar := (coexistBary_continuous F).comp_continuousOn hc
  have hwc := (continuous_apply w).comp_continuousOn hc
  have hcb := coexist_update_continuousOn γ p (fun t => coexistBary F (γ t)) hc hbar
  have hcw := coexist_update_continuousOn γ p (fun t => γ t w) hc hwc
  have hAc (q : Fin 4 → Fin n) : ContinuousOn (A q) (Set.Icc 0 1) :=
    ((orient_continuous q).comp_continuousOn hcb).const_mul _
  have hBc (q : Fin 4 → Fin n) : ContinuousOn (B q) (Set.Icc 0 1) :=
    (((orient_continuous q).comp_continuousOn hcb).sub
      ((orient_continuous q).comp_continuousOn hcw)).const_mul _
  have hmix : ∀ q ∈ J, (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < A q t) ∨
      (∀ t ∈ Set.Icc (0 : ℝ) 1, A q t = 0 ∧ 0 < B q t) := by
    intro q hq
    have hqr : CoexistRequired (insert p S) (insert (insert p F) K) q := (Finset.mem_filter.mp hq).2
    by_cases hQt : coexistQuadLabels q = insert p F
    · right
      intro t ht
      obtain ⟨hz, hpz⟩ := coexist_tile_coefficient h hp hF hu hU hFU hw hwF X hX hs
        (γ t) (hγ t ht) q hqr hQt
      dsimp [A, B]
      rw [hz]
      simpa using hpz
    · left
      intro t ht
      exact coexist_bary_positive h hp hF hu X hX hs (γ t) (hγ t ht) q hqr hQt
  obtain ⟨ε, hε, he⟩ := coexist_finite_uniform_mixed isCompact_Icc (Set.nonempty_Icc.mpr (by norm_num))
    J A B (fun q _ => hAc q) (fun q _ => hBc q) hmix
  refine ⟨ε, hε, ?_⟩
  intro u hu0 hue t ht q hq
  apply (coexist_sign_eq_iff_mul_pos (coexist_orient_ne X hX q hq.1)).mpr
  have hpos := he q (by simp [J, hq]) t ht u hu0 hue
  rw [coexistLift_orient]
  dsimp [A, B] at hpos
  nlinarith

end Laminar
