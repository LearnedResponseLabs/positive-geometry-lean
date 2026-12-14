/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.Defs
noncomputable section
open scoped Matrix
namespace Laminar
variable {n k : ℕ}

theorem convexPosition_iff_convexIndependent (X : Config n k) :
    ConvexPosition X ↔ ConvexIndependent ℝ X := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  constructor
  · intro h i s hm
    exact h i (convexHull_mono (Set.image_mono (by intro j hj; exact hj.2)) hm)
  · intro h i
    have he : (Set.univ : Set (Fin n)) \ {i} = {j | j ≠ i} := by ext j; simp
    simpa only [he] using h i Set.univ

theorem hull_isCompact (X : Config n k) : IsCompact (hull X) := by
  exact (Set.finite_range X).isCompact_convexHull ℝ

lemma affineIndependent_homog (y : Fin (k+1) → Fin k → ℝ) :
    AffineIndependent ℝ y ↔ LinearIndependent ℝ (homog y).row := by
  rw [affineIndependent_iff, linearIndependent_iff']
  constructor
  · intro h s w hw
    have h0 : ∑ i ∈ s, w i = 0 := by
      have := congrFun hw 0
      simpa [homog, Matrix.row, Finset.sum_apply] using this
    have hy : ∑ i ∈ s, w i • y i = 0 := by
      funext j
      have := congrFun hw j.succ
      simpa [homog, Matrix.row, Finset.sum_apply] using this
    exact h s w h0 hy
  · intro h s w h0 hy
    apply h s w
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa [homog, Matrix.row, Finset.sum_apply] using h0
    · have := congrFun hy j
      simpa [homog, Matrix.row, Finset.sum_apply] using this

lemma affineIndependent_iff_homog_det (y : Fin (k+1) → Fin k → ℝ) :
    AffineIndependent ℝ y ↔ (homog y).det ≠ 0 := by
  rw [affineIndependent_homog, Matrix.linearIndependent_rows_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem generalPosition_iff_orient_ne_zero (hn : k + 1 ≤ n) (X : Config n k) :
    GeneralPosition X ↔ ∀ s : Fin (k + 1) → Fin n, Function.Injective s → orient X s ≠ 0 := by
  classical
  constructor
  · intro h s hs
    let r := Finset.univ.image s
    have hr : r.card ≤ k + 1 := by
      calc
        r.card ≤ (Finset.univ : Finset (Fin (k+1))).card := Finset.card_image_le
        _ = k+1 := by simp
    have hi := h r hr
    have he : Function.Injective (fun i : Fin (k+1) => (⟨s i, by simp [r]⟩ : r)) := by
      intro i j hij
      exact hs (congrArg Subtype.val hij)
    exact (affineIndependent_iff_homog_det _).mp (hi.comp_embedding ⟨_, he⟩)
  · intro h r hr
    obtain ⟨u, hru, _, hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ r) hr
      (by simpa using hn : k+1 ≤ (Finset.univ : Finset (Fin n)).card)
    let e : Fin (k+1) ≃ u := (Fintype.equivFinOfCardEq (by simpa using hu)).symm
    have hinj : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
    have hi := (affineIndependent_iff_homog_det _).mpr (h _ hinj)
    have hiu : AffineIndependent ℝ (fun i : u => X i) :=
      (affineIndependent_equiv e).mp hi
    exact hiu.comp_embedding (⟨fun i : r => ⟨i.val, hru i.property⟩,
      fun i j hij => Subtype.ext (congrArg (fun x : u => x.val) hij)⟩ : r ↪ u)

theorem orient_continuous (s : Fin (k + 1) → Fin n) : Continuous fun X : Config n k => orient X s := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact continuous_const
  · exact (continuous_apply j).comp (continuous_apply (s i))

theorem orient_sign_const (X : ℝ → Config n k) (hX : ContinuousOn X (Set.Icc 0 1))
    (s : Fin (k + 1) → Fin n) (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, orient (X t) s ≠ 0) :
    SignType.sign (orient (X 1) s) = SignType.sign (orient (X 0) s) := by
  have hc := (orient_continuous s).comp_continuousOn hX
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  rcases lt_or_gt_of_ne h0 with h0 | h0 <;> rcases lt_or_gt_of_ne h1 with h1 | h1
  · rw [sign_neg h0, sign_neg h1]
  · obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc ⟨h0.le, h1.le⟩
    exact (h t ht he).elim
  · obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hc ⟨h1.le, h0.le⟩
    exact (h t ht he).elim
  · rw [sign_pos h0, sign_pos h1]

theorem gp_path_orient (X : ℝ → Config n k) (hX : ContinuousOn X (Set.Icc 0 1))
    (hgp : ∀ t ∈ Set.Icc (0 : ℝ) 1, GeneralPosition (X t))
    (s : Fin (k + 1) → Fin n) (hs : Function.Injective s) :
    SignType.sign (orient (X 1) s) = SignType.sign (orient (X 0) s) := by
  apply orient_sign_const X hX s
  intro t ht
  have hn : k+1 ≤ n := by simpa using Fintype.card_le_of_injective s hs
  exact (generalPosition_iff_orient_ne_zero hn _).mp (hgp t ht) s hs
end Laminar
