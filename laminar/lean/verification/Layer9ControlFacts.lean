/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherGradient
import Laminar.FisherBarrierDifferential
import Laminar.FisherCatchment
import Laminar.FisherAffine
import Laminar.FixtureProofs

noncomputable section
open scoped Matrix
open Finset
set_option maxHeartbeats 1000000
namespace Laminar.Layer9Controls

def T0 : Fin 4 → Fin 3 → ℝ := ![![0,0,0], ![4,0,0], ![1,5,0], ![1,1,6]]
def W0 : Fin 4 → ℝ := ![1,2,3,5]
def A0 : Fin 4 → Fin 3 → ℝ := ![![45,27,18], ![-120,24,16], ![0,-24/5,4/5], ![0,0,-20/3]]
def B0 : Fin 4 → ℝ := ![180,0,0,0]

lemma T0_det : (homog T0).det = 120 := by
  have hh := Fixtures.orient_three T0 (fun i => i)
  change (homog T0).det = _ at hh
  norm_num [T0, Matrix.cons_val_two, Matrix.cons_val_three] at hh
  exact hh

lemma T0_bary (c : Fin 4 → ℝ) (hc : ∑ i, c i = 1) (i : Fin 4) :
    bary T0 (∑ j, c j • T0 j) i = c i :=
  fisher_bary_combination T0 (by rw [T0_det]; norm_num) c hc i

/-- K1: the seed-7 facets, with face weights 0 and 1 exchanged at the vertices. -/
theorem K1 :
    FacetsOf T0 A0 B0 ∧
    (let m := ∑ v : Fin 4, (![2,1,3,5] v / ∑ u, W0 u) • T0 v
     (fun k : Fin 3 => ∑ i, W0 i * A0 i k / slack A0 B0 i m) = ![-33/8,-11/40,-11/60]) ∧
    (![-33/8,-11/40,-11/60] : Fin 3 → ℝ) ≠ 0 := by
  constructor
  · norm_num [FacetsOf, T0, A0, B0, slack, dotProduct, Fin.forall_fin_succ,
      Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]
  constructor
  · ext k
    fin_cases k <;> norm_num [W0, T0, A0, B0, slack, dotProduct, Fin.sum_univ_succ,
      Matrix.cons_val_two, Matrix.cons_val_three]
  · intro h
    have hh := congrFun h 0
    norm_num at hh

/-- K3: a tangent vector detects the Euclidean-metric substitution, using the actual derivative. -/
theorem K3 :
    (let lam : Fin 4 → ℝ := ![1/10,2/10,3/10,4/10]
     let c : Fin 4 → ℝ := ![3,-1,-2,-4]
     let u : Fin 4 → ℝ := ![1,-1,0,0]
     (∀ i, 0 < lam i) ∧ (∑ i, lam i) = 1 ∧ (∑ i, u i) = 0 ∧
       (∑ i, (c i - (∑ j, c j) * lam i) * u i) = 18/5 ∧
       fderiv ℝ (orientedBarrier c) lam u = 35 ∧ (18/5 : ℝ) ≠ 35) := by
  dsimp
  rw [fisher_fderiv _ _ (by intro i; fin_cases i <;> norm_num)]
  norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]

/-- K7: unoriented positive weights put the proposed centre strictly inside the same tetrahedron. -/
theorem K7 : ∀ i, 0 < bary T0 (∑ v, (W0 v / ∑ u, W0 u) • T0 v) i := by
  have hs : ∑ v, W0 v / ∑ u, W0 u = 1 := by
    norm_num [W0, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]
  intro i
  rw [T0_bary _ hs]
  fin_cases i <;> norm_num [W0, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]

/-- K8: the specified point belongs to the centroid-based hull but not the weighted catchment. -/
theorem K8 :
    (![1/2,1/2,1/2] : Fin 3 → ℝ) ∉ catchment T0 W0 1 ∧
    (![1/2,1/2,1/2] : Fin 3 → ℝ) ∈ convexHull ℝ
      {T0 0, (1/3 : ℝ) • (T0 1 + T0 2 + T0 3), T0 2, T0 3} := by
  have hs : ∑ i : Fin 4, (![3/4,1/12,1/12,1/12] : Fin 4 → ℝ) i = 1 := by
    norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]
  have hp : ∑ i : Fin 4, (![3/4,1/12,1/12,1/12] : Fin 4 → ℝ) i • T0 i = ![1/2,1/2,1/2] := by
    ext k
    fin_cases k <;> norm_num [T0, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]
  constructor
  · intro h
    have hh := h.2 3 (by decide)
    rw [← hp, T0_bary _ hs, T0_bary _ hs] at hh
    norm_num [W0, Matrix.cons_val_three] at hh
  · apply mem_convexHull_of_exists_fintype (![3/4,1/4] : Fin 2 → ℝ)
      (![T0 0, (1/3 : ℝ) • (T0 1 + T0 2 + T0 3)] : Fin 2 → Fin 3 → ℝ)
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]
    · intro i; fin_cases i <;> simp
    · ext k
      fin_cases k <;> norm_num [T0, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]

/-- K11: the projective map changes the barycentric coordinates on a concrete point. -/
theorem K11 :
    bary FisherFixtures.cornerTet (![1/2,1/2,1/2] : Fin 3 → ℝ) = ![-1/2,1/2,1/2,1/2] ∧
    bary (fun i k => FisherFixtures.cornerTet i k / (1 + FisherFixtures.cornerTet i 0))
      (fun k => (![1/2,1/2,1/2] : Fin 3 → ℝ) k / (1 + (1/2 : ℝ))) = ![-1/3,2/3,1/3,1/3] ∧
    (![-1/2,1/2,1/2,1/2] : Fin 4 → ℝ) ≠ ![-1/3,2/3,1/3,1/3] := by
  let z : Fin 4 → Fin 3 → ℝ := ![![0,0,0], ![1/2,0,0], ![0,1,0], ![0,0,1]]
  have hz : (fun i k => FisherFixtures.cornerTet i k / (1 + FisherFixtures.cornerTet i 0)) = z := by
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [FisherFixtures.cornerTet, z, Matrix.cons_val_two, Matrix.cons_val_three]
  rw [hz]
  have hd1 : (homog FisherFixtures.cornerTet).det = 1 := by
    have hh := Fixtures.orient_three FisherFixtures.cornerTet (fun i => i)
    change (homog FisherFixtures.cornerTet).det = _ at hh
    norm_num [FisherFixtures.cornerTet, Matrix.cons_val_two, Matrix.cons_val_three] at hh
    exact hh
  have hd2 : (homog z).det = 1/2 := by
    have hh := Fixtures.orient_three z (fun i => i)
    change (homog z).det = _ at hh
    norm_num [z, FisherFixtures.cornerTet, Matrix.cons_val_two, Matrix.cons_val_three] at hh
    exact hh
  have hs1 : ∑ i : Fin 4, (![-1/2,1/2,1/2,1/2] : Fin 4 → ℝ) i = 1 := by
    norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]
  have hs2 : ∑ i : Fin 4, (![-1/3,2/3,1/3,1/3] : Fin 4 → ℝ) i = 1 := by
    norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]
  have hp1 : ∑ i : Fin 4, (![-1/2,1/2,1/2,1/2] : Fin 4 → ℝ) i • FisherFixtures.cornerTet i = ![1/2,1/2,1/2] := by
    ext k
    fin_cases k <;> norm_num [FisherFixtures.cornerTet, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]
  have hp2 : ∑ i : Fin 4, (![-1/3,2/3,1/3,1/3] : Fin 4 → ℝ) i • z i =
      (fun k => (![1/2,1/2,1/2] : Fin 3 → ℝ) k / (1 + (1/2 : ℝ))) := by
    ext k
    fin_cases k <;> norm_num [z, FisherFixtures.cornerTet, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]
  constructor
  · conv_lhs => rw [← hp1]
    funext i
    exact fisher_bary_combination _ (by rw [hd1]; norm_num) _ hs1 i
  constructor
  · change bary z _ = _
    conv_lhs => rw [← hp2]
    funext i
    exact fisher_bary_combination _ (by rw [hd2]; norm_num) _ hs2 i
  · intro h
    have hh := congrFun h 0
    norm_num at hh

/-- The nonzero first coordinate in K1 is the actual directional derivative. -/
theorem K1_derivative :
    (let m := ∑ v : Fin 4, (![2,1,3,5] v / ∑ u, W0 u) • T0 v
     fderiv ℝ (barrier A0 B0 W0) m (![1,0,0] : Fin 3 → ℝ) = -33/8) := by
  dsimp
  rw [fisher_barrier_fderiv _ _ _ _ _ (by
    intro i
    fin_cases i <;> norm_num [W0, T0, A0, B0, slack, dotProduct, Fin.sum_univ_succ,
      Matrix.cons_val_two, Matrix.cons_val_three])]
  norm_num [W0, T0, A0, B0, slack, dotProduct, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.cons_val_three]

/-- The wrong point in K1 is interior, so its nonzero derivative is an interior defect. -/
theorem K1_interior :
    ∀ i, 0 < bary T0 (∑ v : Fin 4, (![2,1,3,5] v / ∑ u, W0 u) • T0 v) i := by
  have hs : ∑ v : Fin 4, (![2,1,3,5] v / ∑ u, W0 u) = 1 := by
    norm_num [W0, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]
  intro i
  rw [T0_bary _ hs]
  fin_cases i <;> norm_num [W0, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]

/-- Closed-hull membership accompanies the positive coordinates of K7. -/
theorem K7_inside : (∑ v, (W0 v / ∑ u, W0 u) • T0 v) ∈ convexHull ℝ (Set.range T0) :=
  (fisher_bary_hull T0 (by rw [T0_det]; norm_num) _).mpr (fun i => (K7 i).le)

end Laminar.Layer9Controls
