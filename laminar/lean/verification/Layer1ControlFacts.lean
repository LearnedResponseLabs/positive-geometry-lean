/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CellCovering
import Laminar.CellFixtureProofs
noncomputable section
open scoped Matrix
namespace Laminar.Layer1Controls
open Laminar Laminar.CellFixtures
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail Fin.castSucc Fin.castAdd Fin.castLE Fin.succ Fin.reduceFinMk

/-- Deliberately wrong sign: the complementary vertices are on the same geometric side. -/
def sameGeometricPairs (X : Config (k+2) k) : Finset (Finset (Fin (k+2))) :=
  (Finset.univ.powersetCard 2).filter fun p => ∃ (i j : Fin (k+2)) (hij : i ≠ j),
    p = {i,j} ∧ 0 < sideForm X hij (X i) * sideForm X hij (X j)

lemma tetra_opposite (i j : Fin 5) : cellCircuit tetraPlus i * cellCircuit tetraPlus j < 0 ↔
    (i = 4 ∧ j ≠ 4) ∨ (i ≠ 4 ∧ j = 4) := by
  fin_cases i <;> fin_cases j <;> norm_num [tetraPlus_circuit, Fin.ext_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

/-- Control 1 reaches the reversed geometric sign: four pairs instead of six. -/
theorem same_geometric_side_count : (sameGeometricPairs tetraPlus).card = 4 ∧
    (splitPairs tetraPlus).card = 6 := by
  constructor
  · have he : sameGeometricPairs tetraPlus =
        (Finset.univ.powersetCard 2).filter (fun p : Finset (Fin 5) =>
          ∃ i j : Fin 5, i ≠ j ∧ p = {i,j} ∧ ((i = 4 ∧ j ≠ 4) ∨ (i ≠ 4 ∧ j = 4))) := by
      ext p
      simp only [sameGeometricPairs, Finset.mem_filter]
      simp_rw [supporting_iff tetraPlus tetraPlus_gp, tetra_opposite]
      simp [and_left_comm, and_assoc]
    rw [he]
    decide
  · exact tetraPlus_splits

/-- Control 2 reaches the use of the unconstrained count as an admissible count. -/
theorem six_splits_none_admissible : (splitPairs tetraPlus).card = 6 ∧
    ¬ ∃ (i j : Fin 5) (hij : i ≠ j), SplitPair tetraPlus hij ∧
      ∀ Fs ∈ threeFacets, Avoids tetraPlus hij Fs := by
  refine ⟨tetraPlus_splits, ?_⟩
  rintro ⟨i,j,hij,hs,hav⟩
  obtain ⟨Fs,hFs,hn⟩ := tetraPlus_frozen i j hij hs
  exact hn (hav Fs hFs)

lemma split01 : SplitPair tetraPlus (by decide : (0 : Fin 5) ≠ 1) := by
  rw [splitPair_iff tetraPlus tetraPlus_gp]
  norm_num [tetraPlus_circuit, Matrix.cons_val_two, Matrix.cons_val_three]

lemma split23 : SplitPair tetraPlus (by decide : (2 : Fin 5) ≠ 3) := by
  rw [splitPair_iff tetraPlus tetraPlus_gp]
  norm_num [tetraPlus_circuit, Matrix.cons_val_two, Matrix.cons_val_three]

lemma avoids23 : ∀ Fs ∈ twoFacets, Avoids tetraPlus (by decide : (2 : Fin 5) ≠ 3) Fs := by
  intro Fs hFs
  rw [avoids_iff tetraPlus tetraPlus_gp _ split23 Fs (tetraPlus_two_supporting Fs hFs)]
  simp only [twoFacets, Finset.mem_insert, Finset.mem_singleton] at hFs
  rcases hFs with rfl | rfl <;> decide

/-- Control 5 reaches the off-by-one bound with the admissible pair 2,3. -/
theorem two_touched_not_frozen : (posSide tetraPlus).card ≤ 1 ∧
    2 ≤ (touched (negSide tetraPlus) twoFacets).card ∧
    SplitPair tetraPlus (by decide : (2 : Fin 5) ≠ 3) ∧
    (∀ Fs ∈ twoFacets, Avoids tetraPlus (by decide : (2 : Fin 5) ≠ 3) Fs) ∧
    ¬ Frozen tetraPlus twoFacets := by
  refine ⟨?_, ?_, split23, avoids23, tetraPlus_not_frozen⟩
  · rw [tetraPlus_sides.1]; decide
  · rw [tetraPlus_sides.2]; decide

lemma triangle_mem (y : Fin 3 → ℝ) (h0 : 0 ≤ y 0) (h1 : 0 ≤ y 1)
    (hs : y 0 + y 1 ≤ 1) (h2 : y 2 = 0) :
    y ∈ convexHull ℝ (tetraPlus '' ({0,1,2} : Set (Fin 5))) := by
  apply mem_convexHull_of_exists_fintype (w := ![1-y 0-y 1, y 0, y 1])
    (z := fun i : Fin 3 => tetraPlus (![0,1,2] i))
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_succ]
  · intro i; fin_cases i <;> simp
  · ext j; fin_cases j <;> simp [Fin.sum_univ_succ, tetraPlus, h2]

lemma triangle_plane {y : Fin 3 → ℝ}
    (hy : y ∈ affineSpan ℝ (convexHull ℝ (tetraPlus '' ({0,1,2} : Set (Fin 5))))) : y 2 = 0 := by
  let A := (LinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).ker.toAffineSubspace
  have hA : affineSpan ℝ (convexHull ℝ (tetraPlus '' ({0,1,2} : Set (Fin 5)))) ≤ A := by
    apply affineSpan_le.mpr
    apply convexHull_min ?_ A.convex
    rintro _ ⟨i, hi, rfl⟩
    change tetraPlus i 2 = 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl <;> norm_num [tetraPlus]
  exact hA hy

lemma triangle_relint (y : Fin 3 → ℝ) (h0 : 0 < y 0) (h1 : 0 < y 1)
    (hs : y 0 + y 1 < 1) (h2 : y 2 = 0) :
    y ∈ intrinsicInterior ℝ (convexHull ℝ (tetraPlus '' ({0,1,2} : Set (Fin 5)))) := by
  let C := convexHull ℝ (tetraPlus '' ({0,1,2} : Set (Fin 5)))
  let A := affineSpan ℝ C
  have hyC : y ∈ C := triangle_mem y h0.le h1.le hs.le h2
  let y' : A := ⟨y, subset_affineSpan ℝ C hyC⟩
  have ho : IsOpen {z : A | 0 < z.val 0 ∧ 0 < z.val 1 ∧ z.val 0 + z.val 1 < 1} := by
    have h0o : IsOpen {z : A | 0 < z.val 0} := isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)
    have h1o : IsOpen {z : A | 0 < z.val 1} := isOpen_lt continuous_const ((continuous_apply 1).comp continuous_subtype_val)
    have hso : IsOpen {z : A | z.val 0 + z.val 1 < 1} := isOpen_lt (((continuous_apply 0).comp continuous_subtype_val).add
      ((continuous_apply 1).comp continuous_subtype_val)) continuous_const
    exact h0o.inter (h1o.inter hso)
  refine ⟨y', mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
  apply Filter.mem_of_superset (ho.mem_nhds (show y' ∈ _ from ⟨h0,h1,hs⟩))
  intro z hz
  exact triangle_mem z hz.1.le hz.2.1.le hz.2.2.le (triangle_plane z.property)

lemma sideForm01 (y : Fin 3 → ℝ) : sideForm tetraPlus (by decide : (0 : Fin 5) ≠ 1) y =
    (3 * y 0 + y 1 + y 2 - 1) / 5 := by
  have ho : othersOf (by decide : (0 : Fin 5) ≠ 1) = ![2,3,4] := by
    symm
    exact Finset.orderEmbOfFin_unique (card_others (by decide : (0 : Fin 5) ≠ 1))
      (by decide) (by decide)
  unfold sideForm
  rw [ho]
  change orient (Fin.snoc (fun m => tetraPlus (![2,3,4] m)) y) id = _
  rw [Laminar.Fixtures.orient_three]
  norm_num [Fin.snoc, Fin.castLT, Fin.reduceFinMk, Fin.ext_iff, tetraPlus, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.vecHead, Matrix.vecTail]
  ring

/-- Control 3 gives the specified relative-interior witness, not a timeout or import failure. -/
theorem omitted_facet_condition : SplitPair tetraPlus (by decide : (0 : Fin 5) ≠ 1) ∧
    (![1/6,1/2,0] : Fin 3 → ℝ) ∈ intrinsicInterior ℝ
      (convexHull ℝ (tetraPlus '' ({0,1,2} : Set (Fin 5)))) ∧
    sideForm tetraPlus (by decide : (0 : Fin 5) ≠ 1) ![1/6,1/2,0] = 0 := by
  refine ⟨split01, triangle_relint _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [sideForm01]
  norm_num

lemma cover_witness_in_hull : (![3/10,3/10,1/20] : Fin 3 → ℝ) ∈ hull tetraPlus := by
  apply mem_convexHull_of_exists_fintype (w := ![7/20,3/10,3/10,1/20])
    (z := fun i : Fin 4 => tetraPlus i.castSucc)
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]
  · intro i; exact ⟨i.castSucc,rfl⟩
  · ext j; fin_cases j <;> norm_num [Fin.sum_univ_succ, tetraPlus, Fin.castSucc]

set_option maxRecDepth 512 in
lemma cover_witness_not_child1 : (![3/10,3/10,1/20] : Fin 3 → ℝ) ∉
    convexHull ℝ (tetraPlus '' {m | m ≠ (1 : Fin 5)}) := by
  let f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (dotProductBilin ℝ ℝ ![-1,0,1]).toAffineMap
  have hh : convexHull ℝ (tetraPlus '' {m | m ≠ (1 : Fin 5)}) ⊆ f ⁻¹' Set.Ici 0 := by
    apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage f)
    rintro _ ⟨i, hi, rfl⟩
    change 0 ≤ ![-1,0,1] ⬝ᵥ tetraPlus i
    fin_cases i <;> try {norm_num [Fin.ext_iff] at hi}
    all_goals norm_num [dotProduct, Fin.sum_univ_succ, tetraPlus]
  intro h
  have hn := hh h
  change 0 ≤ ![-1,0,1] ⬝ᵥ (![3/10,3/10,1/20] : Fin 3 → ℝ) at hn
  norm_num [dotProduct, Fin.sum_univ_succ] at hn

set_option maxRecDepth 512 in
lemma cover_witness_not_child0 : (![3/10,3/10,1/20] : Fin 3 → ℝ) ∉
    convexHull ℝ (tetraPlus '' {m | m ≠ (0 : Fin 5)}) := by
  let f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (dotProductBilin ℝ ℝ ![1,1,3]).toAffineMap + AffineMap.const ℝ _ (-1)
  have hh : convexHull ℝ (tetraPlus '' {m | m ≠ (0 : Fin 5)}) ⊆ f ⁻¹' Set.Ici 0 := by
    apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage f)
    rintro _ ⟨i, hi, rfl⟩
    change 0 ≤ ![1,1,3] ⬝ᵥ tetraPlus i + (-1)
    have hi' : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      change i ≠ 0 at hi
      omega
    rcases hi' with rfl | rfl | rfl | rfl <;>
      norm_num [dotProduct, Fin.sum_univ_succ, tetraPlus]
  intro h
  have hn := hh h
  change 0 ≤ ![1,1,3] ⬝ᵥ (![3/10,3/10,1/20] : Fin 3 → ℝ) + (-1) at hn
  norm_num [dotProduct, Fin.sum_univ_succ] at hn

/-- Control 4 gives the specified point in the hull and outside both children. -/
theorem not_every_split_covers : SplitPair tetraPlus (by decide : (0 : Fin 5) ≠ 1) ∧
    (![3/10,3/10,1/20] : Fin 3 → ℝ) ∈ hull tetraPlus ∧
    (![3/10,3/10,1/20] : Fin 3 → ℝ) ∉ convexHull ℝ (tetraPlus '' {m | m ≠ (1 : Fin 5)}) ∧
    (![3/10,3/10,1/20] : Fin 3 → ℝ) ∉ convexHull ℝ (tetraPlus '' {m | m ≠ (0 : Fin 5)}) :=
  ⟨split01, cover_witness_in_hull, cover_witness_not_child1, cover_witness_not_child0⟩
end Laminar.Layer1Controls
