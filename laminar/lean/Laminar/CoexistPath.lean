/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistLift
import Laminar.CoexistTarget

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}
set_option maxHeartbeats 1000000

lemma coexist_partial_eqOn {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (X Y : Config n 3) (he : ∀ i ∈ S, X i = Y i) : CoexistPartial S K X Y := by
  intro q hq
  have hh : Y ∘ q = X ∘ q := by
    funext i
    exact (he (q i) (hq.2.1 (mem_coexistQuadLabels.mpr ⟨i, rfl⟩))).symm
  change SignType.sign (homog (Y ∘ q)).det = _
  rw [hh]
  rfl

lemma coexist_join_update {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (X B : Config n 3) (p : Fin n) (y : Fin 3 → ℝ)
    (hB : CoexistPartial S K X B) (hy : CoexistPartial S K X (Function.update B p y)) :
    JoinedIn {Z | CoexistPartial S K X Z} B (Function.update B p y) := by
  let f (t : ℝ) := Function.update B p ((1-t) • B p + t • y)
  have hf : ContinuousOn f (Set.Icc 0 1) :=
    coexist_update_continuousOn (fun _ => B) p _ continuousOn_const (by fun_prop)
  apply JoinedIn.ofLine hf (by simp [f]) (by simp [f])
  rintro Z ⟨t, ht, rfl⟩
  exact coexistPartial_update_convex S K X B p
    (by simpa using hB) hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- Two realizations that agree on a chosen growth prefix are joined while
the prescribed tile and boundary orientations persist. -/
lemma RealizeGrowth.coexist_join {A S : Finset (Fin n)} {B K : Finset (Finset (Fin n))}
    (g : RealizeGrowth A B S K) (hA : TetStack A B)
    (X Y : Config n 3) (hX : GeneralPosition X) (hY : GeneralPosition Y)
    (hsX : Stacking X S K) (hsY : Stacking Y S K) (he : ∀ i ∈ A, X i = Y i) :
    JoinedIn {Z | CoexistPartial S K X Z} X Y := by
  induction g with
  | refl =>
    let f (t : ℝ) : Config n 3 := (1-t) • X + t • Y
    have hf : ContinuousOn f (Set.Icc 0 1) := by fun_prop
    apply JoinedIn.ofLine hf (by simp [f]) (by simp [f])
    rintro Z ⟨t, ht, rfl⟩
    apply coexist_partial_eqOn
    intro i hi
    change X i = (1-t) • X i + t • Y i
    rw [← he i hi, ← add_smul]
    simp
  | @stack S F B K p g hp hF hu ih =>
    have hS := g.tetStack hA
    have hsXold := coexist_unstack X hX hS hp hF hu hsX
    have hsYold := coexist_unstack Y hY hS hp hF hu hsY
    have hj := ih hA hsXold hsYold
    let γ : ℝ → Config n 3 := hj.somePath.extend
    have hc : ContinuousOn γ (Set.Icc 0 1) := hj.somePath.continuous_extend.continuousOn
    have hγ0 : γ 0 = X := hj.somePath.extend_zero
    have hγ1 : γ 1 = Y := hj.somePath.extend_one
    have hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, CoexistPartial S K X (γ t) := by
      intro t ht
      rw [show γ t = hj.somePath ⟨t, ht⟩ from hj.somePath.extend_apply ht]
      exact hj.somePath_mem ⟨t, ht⟩
    obtain ⟨U, ⟨hU, hFU⟩, huniq⟩ := hu
    have hu' : ∃! T, T ∈ K ∧ F ⊆ T := ⟨U, ⟨hU, hFU⟩, huniq⟩
    obtain ⟨w, hw, hwF⟩ : ∃ w ∈ U, w ∉ F := by
      by_contra hh
      have hsub : U ⊆ F := by intro a ha; by_contra hn; exact hh ⟨a, ha, hn⟩
      have := Finset.card_le_card hsub
      rw [hS.tile_card U hU, hF] at this
      omega
    obtain ⟨ε, hε, hεlift⟩ := coexist_lift_path hS hp hF hu' hU hFU hw hwF X hX hsX γ hc hγ
    obtain ⟨η, hη, hηlift⟩ := coexist_lift_path hS hp hF hu' hU hFU hw hwF Y hY hsY
      (fun _ => Y) continuousOn_const (fun _ _ => CoexistPartial.refl S K Y)
    let δ := min ε η
    have hδ : 0 < δ := lt_min hε hη
    let L := coexistLift γ p (fun t => coexistBary F (γ t)) (fun t => γ t w) δ
    let x := (1+δ) • coexistBary F X + (-δ) • X w
    let y := (1+δ) • coexistBary F Y + (-δ) • Y w
    have hL0 : L 0 = Function.update X p x := by simp [L, coexistLift, hγ0, x]
    have hL1 : L 1 = Function.update Y p y := by simp [L, coexistLift, hγ1, y]
    have hLX : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        CoexistPartial (insert p S) (insert (insert p F) K) X (L t) :=
      hεlift δ hδ (min_le_left _ _)
    have hLY : CoexistPartial (insert p S) (insert (insert p F) K) Y (Function.update Y p y) := by
      simpa [coexistLift, y] using hηlift δ hδ (min_le_right _ _) 0 (by norm_num)
    have hXx : CoexistPartial (insert p S) (insert (insert p F) K) X (Function.update X p x) := by
      simpa only [hL0] using hLX 0 (by norm_num)
    have hXy : CoexistPartial (insert p S) (insert (insert p F) K) X (Function.update Y p y) := by
      simpa only [hL1] using hLX 1 (by norm_num)
    have hXY : CoexistPartial (insert p S) (insert (insert p F) K) X Y :=
      fun q hq => (hLY q hq).symm.trans (hXy q hq)
    have hLc : ContinuousOn L (Set.Icc 0 1) := coexistLift_continuousOn γ p _ _ δ hc
      ((coexistBary_continuous F).comp_continuousOn hc) ((continuous_apply w).comp_continuousOn hc)
    have hmiddle : JoinedIn {Z | CoexistPartial (insert p S) (insert (insert p F) K) X Z}
        (Function.update X p x) (Function.update Y p y) :=
      JoinedIn.ofLine hLc hL0 hL1 (by rintro Z ⟨t, ht, rfl⟩; exact hLX t ht)
    exact (coexist_join_update X X p x (CoexistPartial.refl _ _ X) hXx).trans
      (hmiddle.trans (coexist_join_update X Y p y hXY hXy).symm)

theorem exists_path_to_separable {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K) {c : Fin n → Bool}
    (hc : Balanced K c) {X : Config n 3} (hX : Realizes X K) :
    ∃ γ : ℝ → Config n 3, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = X ∧ Realizes (γ 1) K ∧ Separable (γ 1) c ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, FillPersists K X (γ t) := by
  obtain ⟨T, hT⟩ := hK.nonempty
  obtain ⟨Y, hY, hsep, he⟩ := coexist_separable_fixed_tile hK hc hX hT
  have hj := (realize_growth_root hK hT).coexist_join (TetStack.tile (hK.tile_card T hT))
    X Y hX.1 hY.1 hX.2 hY.2 he
  refine ⟨hj.somePath.extend, hj.somePath.continuous_extend.continuousOn, hj.somePath.extend_zero,
    ?_, ?_, ?_⟩
  · simpa only [Path.extend_one] using hY
  · simpa only [Path.extend_one] using hsep
  · intro t ht
    rw [hj.somePath.extend_apply ht]
    exact coexistPartial_univ_fill hK (hj.somePath_mem ⟨t, ht⟩)

end Laminar
