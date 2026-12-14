/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipCell
import Laminar.CellCovering

noncomputable section
namespace Laminar
variable {k : ℕ}

/-- Normalize a dependence with just one positive coefficient into convex weights for that vertex. -/
lemma flip_single_positive_mem (X : Config (k+2) k) (c : Fin (k+2) → ℝ)
    (hc0 : ∑ i, c i = 0) (hcX : ∑ i, c i • X i = 0)
    (w : Fin (k+2)) (hw : 0 < c w) (hr : ∀ i, i ≠ w → c i ≤ 0) :
    X w ∈ convexHull ℝ (X '' {i | i ≠ w}) := by
  classical
  have hs : ∑ i ∈ Finset.univ.erase w, c i = - c w := by
    have h := Finset.sum_erase_add Finset.univ c (Finset.mem_univ w)
    rw [hc0] at h
    linarith
  have hv : ∑ i ∈ Finset.univ.erase w, c i • X i = -(c w • X w) := by
    apply eq_neg_of_add_eq_zero_left
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ w)]
    exact hcX
  let b : Fin (k+2) → ℝ := fun i => -(c w)⁻¹ * c i
  have hb : ∀ i ∈ Finset.univ.erase w, 0 ≤ b i := by
    intro i hi
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hw.le))
      (hr i (Finset.mem_erase.mp hi).1)
  have hb1 : ∑ i ∈ Finset.univ.erase w, b i = 1 := by
    simp only [b,← Finset.mul_sum,hs]
    field_simp
  have hbX : ∑ i ∈ Finset.univ.erase w, b i • X i = X w := by
    calc
      _ = -(c w)⁻¹ • (∑ i ∈ Finset.univ.erase w, c i • X i) := by
        simp only [b,mul_smul,Finset.smul_sum]
      _ = X w := by rw [hv,smul_neg,smul_smul]; simp [hw.ne']
  rw [← hbX]
  exact (convex_convexHull ℝ _).sum_mem hb hb1
    (fun i hi => subset_convexHull ℝ _ ⟨i,(Finset.mem_erase.mp hi).1,rfl⟩)

lemma flip_sides_card_add (X : Config (k+2) k) (hgp : GeneralPosition X) :
    (posSide X).card + (negSide X).card = k+2 := by
  classical
  have hu : posSide X ∪ negSide X = Finset.univ := by
    ext i
    simp only [posSide,negSide,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact (lt_or_gt_of_ne (cellCircuit_ne_zero X hgp i)).symm
  rw [← Finset.card_union_of_disjoint (sides_disjoint X),hu]
  simp

lemma flip_sides_card_ge_two (X : Config (k+2) k) (hgp : GeneralPosition X)
    (hcp : ConvexPosition X) : 2 ≤ (posSide X).card ∧ 2 ≤ (negSide X).card := by
  classical
  have hc0 : ∑ i, cellCircuit X i = 0 := (circuit_relation X id).1
  have hcX : ∑ i, cellCircuit X i • X i = 0 := (circuit_relation X id).2
  constructor
  · by_contra h
    have hc : (posSide X).card = 1 := by
      have := Finset.card_pos.mpr (posSide_nonempty X hgp); omega
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc
    have hp : 0 < cellCircuit X w := by
      have : w ∈ posSide X := by rw [hw]; simp
      exact (Finset.mem_filter.mp this).2
    apply hcp w
    apply flip_single_positive_mem X (cellCircuit X) hc0 hcX w hp
    intro i hi
    by_contra hn
    have hm : i ∈ posSide X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge hn⟩
    rw [hw] at hm
    exact hi (Finset.mem_singleton.mp hm)
  · by_contra h
    have hc : (negSide X).card = 1 := by
      have := Finset.card_pos.mpr (negSide_nonempty X hgp); omega
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc
    have hp : cellCircuit X w < 0 := by
      have : w ∈ negSide X := by rw [hw]; simp
      exact (Finset.mem_filter.mp this).2
    apply hcp w
    apply flip_single_positive_mem X (fun i => -cellCircuit X i)
      (by simp [hc0]) (by simp [neg_smul,Finset.sum_neg_distrib,hcX]) w (by simpa using hp)
    intro i hi
    by_contra hn
    have hm : i ∈ negSide X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩
    rw [hw] at hm
    exact hi (Finset.mem_singleton.mp hm)

theorem fiveCell_sides (X : Config 5 3) (hgp : GeneralPosition X) (hcp : ConvexPosition X) :
    ((posSide X).card = 2 ∧ (negSide X).card = 3) ∨ ((posSide X).card = 3 ∧ (negSide X).card = 2) := by
  have := flip_sides_card_ge_two X hgp hcp
  have := flip_sides_card_add X hgp
  omega

end Laminar
