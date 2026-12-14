/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FiberDensityFace

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar.FiberDensityControls

lemma corner_det : (homog FisherFixtures.cornerTet).det = 1 := by
  have hh := Fixtures.orient_three FisherFixtures.cornerTet (fun i => i)
  change (homog FisherFixtures.cornerTet).det = _ at hh
  norm_num [FisherFixtures.cornerTet, Matrix.cons_val_two, Matrix.cons_val_three] at hh
  exact hh

lemma stretched_det : (homog FisherFixtures.stretchedTet).det = 2 := by
  have hh := Fixtures.orient_three FisherFixtures.stretchedTet (fun i => i)
  change (homog FisherFixtures.stretchedTet).det = _ at hh
  norm_num [FisherFixtures.stretchedTet, Matrix.cons_val_two, Matrix.cons_val_three] at hh
  exact hh

lemma stretched_areas : faceArea FisherFixtures.stretchedTet = ![3/2,1/2,1,1] := by
  ext i
  fin_cases i <;> norm_num [faceArea, triArea, FisherFixtures.stretchedTet,
    Fin.sum_univ_succ, crossProduct, Fin.succAbove, Fin.reduceFinMk, Fin.lt_def,
    Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

/-- Carried unit weights on the stretched tetrahedron do not give equal average densities. -/
theorem K2 :
    avgFiberDensity FisherFixtures.stretchedTet (fun _ => 1) 1 1 = 1 ∧
    avgFiberDensity FisherFixtures.stretchedTet (fun _ => 1) 1 2 = 1/2 ∧
    avgFiberDensity FisherFixtures.stretchedTet (fun _ => 1) 1 3 = 1/2 := by
  have hy : (homog FisherFixtures.stretchedTet).det ≠ 0 := by rw [stretched_det]; norm_num
  rw [avgFiberDensity_eq _ hy _ (by intro i; norm_num) _ (by norm_num) _ (by decide),
    avgFiberDensity_eq _ hy _ (by intro i; norm_num) _ (by norm_num) _ (by decide),
    avgFiberDensity_eq _ hy _ (by intro i; norm_num) _ (by norm_num) _ (by decide)]
  norm_num [stretched_areas,sinkWeight,Matrix.cons_val_two,Matrix.cons_val_three]

def flatTet : Fin 4 → Fin 3 → ℝ :=
  ![![1,1,0],![0,0,0],![4,0,0],![0,4,0]]

/-- Without nondegeneracy the strict area factor can equal one. -/
theorem K6 : (homog flatTet).det = 0 ∧ faceArea flatTet 0 = 8 ∧
    faceArea flatTet 0 = sinkWeight (faceArea flatTet) := by
  have hd := Fixtures.orient_three flatTet (fun i => i)
  change (homog flatTet).det = _ at hd
  norm_num [flatTet,Matrix.cons_val_two,Matrix.cons_val_three] at hd
  refine ⟨hd,?_,?_⟩ <;>
    norm_num [faceArea,triArea,flatTet,sinkWeight,Fin.sum_univ_succ,crossProduct,
      Fin.succAbove,Fin.reduceFinMk,Fin.lt_def,Fin.castSucc,Fin.castAdd,Fin.castLE,
      Fin.succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail]

/-- A source seed has zero source coordinate at time zero. -/
theorem K7 : fisherFlow (orientW (fun _ => 1)) (seedBary ![1/3,1/3]) 0 0 = 0 := by
  simp [fisherFlow,rho,seedBary]

/-- The excluded source index is in its formal catchment, but the endpoint is off the source face. -/
theorem K8 :
    sectionPoint FisherFixtures.cornerTet 0 ![1/2,1/4] ∈ catchment FisherFixtures.cornerTet (fun _ => 1) 0 ∧
    exitPoint FisherFixtures.cornerTet (fun _ => 1) ![1/2,1/4] ∉ sinkFace FisherFixtures.cornerTet 0 := by
  have hy : (homog FisherFixtures.cornerTet).det ≠ 0 := by rw [corner_det]; norm_num
  have hμ : (![1/2,1/4] : Fin 2 → ℝ) ∈ paramTriangle := by norm_num [paramTriangle]
  constructor
  · simp only [catchment,Set.mem_setOf_eq,seedBary_eq_bary _ hy]
    constructor
    · exact fiberDensity_seed_nonneg _ hμ
    · intro j hj
      fin_cases j <;> norm_num [seedBary] at *
  · intro hx
    have h := hx.2
    rw [fiberDensity_exit_bary _ hy, fiberDensity_flow_exit _ (by intro i; norm_num) _ hμ] at h
    norm_num [seedBary,orientW,exitRatio,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail] at h

/-- An outside parameter can map off the closed sink face. -/
theorem K11 : sinkPoint FisherFixtures.cornerTet 2 3 ![3/2,1/4] ∉ sinkFace FisherFixtures.cornerTet 1 := by
  have hy : (homog FisherFixtures.cornerTet).det ≠ 0 := by rw [corner_det]; norm_num
  intro hx
  have h := hx.1 3
  rw [fiberDensity_sink_bary _ hy 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at h
  norm_num [show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 2 by decide] at h

end Laminar.FiberDensityControls
