/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualCircuitSparse

noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {k : ℕ}

lemma dual_circuit_small (X : Config (k+2) k) (hk : k ≤ 3) (hgp : GeneralPosition X)
    (x : Fin k → ℝ) (hx : x ∈ hull X) (hgen : Generic X x) :
    dualVolume (hull X) x = ∑ j ∈ posSide X, simplexForm (X ∘ j.succAbove) x ∧
    dualVolume (hull X) x = ∑ j ∈ negSide X, simplexForm (X ∘ j.succAbove) x := by
  classical
  have hcover : posSide X ∪ negSide X = Finset.univ := by
    ext i
    simp only [posSide,negSide,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact (cellCircuit_ne_zero X hgp i).lt_or_gt.symm
  have hcard : (posSide X).card + (negSide X).card = k+2 := by
    rw [← Finset.card_union_of_disjoint (sides_disjoint X),hcover,Finset.card_univ,Fintype.card_fin]
  have hsmall : (posSide X).card ≤ 2 ∨ (negSide X).card ≤ 2 := by omega
  obtain ⟨hc0,hcX⟩ := circuit_relation X id
  change ∑ i,cellCircuit X i=0 at hc0
  change ∑ i,cellCircuit X i • X i=0 at hcX
  have hflip := circuit_flip X hgp x hgen
  rcases hsmall with hsmall | hsmall
  · have hp : ∃ i,0<cellCircuit X i := by
      obtain ⟨i,hi⟩ := posSide_nonempty X hgp
      exact ⟨i,(Finset.mem_filter.mp hi).2⟩
    have h := dual_circuit_sparse X hgp (cellCircuit X) hc0 hcX (cellCircuit_ne_zero X hgp)
      hp hsmall x hgen hx
    change dualVolume (hull X) x = ∑ j ∈ posSide X, _ at h
    exact ⟨h,h.trans hflip⟩
  · have hp : ∃ i,0 < -cellCircuit X i := by
      obtain ⟨i,hi⟩ := negSide_nonempty X hgp
      exact ⟨i,neg_pos.mpr (Finset.mem_filter.mp hi).2⟩
    have hn0 : (∑ i,-cellCircuit X i)=0 := by rw [Finset.sum_neg_distrib,hc0,neg_zero]
    have hnX : (∑ i,(-cellCircuit X i) • X i)=0 := by simp [neg_smul,Finset.sum_neg_distrib,hcX]
    have hnc : (Finset.univ.filter fun i => 0 < -cellCircuit X i).card ≤ 2 := by
      simpa only [neg_pos,negSide] using hsmall
    have h := dual_circuit_sparse X hgp (fun i => -cellCircuit X i) hn0 hnX
      (fun i => neg_ne_zero.mpr (cellCircuit_ne_zero X hgp i)) hp hnc x hgen hx
    simp only [neg_pos] at h
    change dualVolume (hull X) x = ∑ j ∈ negSide X, _ at h
    exact ⟨h.trans hflip.symm,h⟩

theorem dualVolume_circuit_two (X : Config 4 2) (hgp : GeneralPosition X) (x : Fin 2 → ℝ)
    (hx : x ∈ interior (hull X)) (hgen : Generic X x) :
    dualVolume (hull X) x = ∑ j ∈ posSide X, simplexForm (X ∘ j.succAbove) x ∧
      dualVolume (hull X) x = ∑ j ∈ negSide X, simplexForm (X ∘ j.succAbove) x := by
  exact dual_circuit_small X (by norm_num) hgp x (interior_subset hx) hgen

theorem dualVolume_circuit_three (X : Config 5 3) (hgp : GeneralPosition X) (x : Fin 3 → ℝ)
    (hx : x ∈ interior (hull X)) (hgen : Generic X x) :
    dualVolume (hull X) x = ∑ j ∈ posSide X, simplexForm (X ∘ j.succAbove) x ∧
      dualVolume (hull X) x = ∑ j ∈ negSide X, simplexForm (X ∘ j.succAbove) x := by
  exact dual_circuit_small X (by norm_num) hgp x (interior_subset hx) hgen

end Laminar
