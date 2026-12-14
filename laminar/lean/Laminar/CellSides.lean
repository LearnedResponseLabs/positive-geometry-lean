/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CellPorts
import Laminar.Circuits

noncomputable section
open scoped Matrix
namespace Laminar
variable {k : ℕ}

theorem cellCircuit_ne_zero (X : Config (k + 2) k) (hgp : GeneralPosition X) (i : Fin (k + 2)) :
    cellCircuit X i ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ (by norm_num))
  exact (generalPosition_iff_orient_ne_zero (by omega) X).mp hgp _
    (Function.injective_id.comp Fin.succAbove_right_injective)

theorem posSide_nonempty (X : Config (k + 2) k) (hgp : GeneralPosition X) : (posSide X).Nonempty := by
  classical
  by_contra h
  have hn : ∀ i, cellCircuit X i ≤ 0 := by simpa [posSide, Finset.nonempty_iff_ne_empty] using h
  have hz := (circuit_relation X id).1
  have he := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hn i)).mp hz
  exact cellCircuit_ne_zero X hgp 0 (he 0 (Finset.mem_univ _))

theorem negSide_nonempty (X : Config (k + 2) k) (hgp : GeneralPosition X) : (negSide X).Nonempty := by
  classical
  by_contra h
  have hn : ∀ i, 0 ≤ cellCircuit X i := by simpa [negSide, Finset.nonempty_iff_ne_empty] using h
  have hz := (circuit_relation X id).1
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz
  exact cellCircuit_ne_zero X hgp 0 (he 0 (Finset.mem_univ _))

lemma othersOf_ne {i j : Fin (k + 2)} (hij : i ≠ j) (m : Fin k) :
    othersOf hij m ≠ i ∧ othersOf hij m ≠ j := by
  have h := (Finset.univ \ {i, j}).orderEmbOfFin_mem (card_others hij) m
  have hn := (Finset.mem_sdiff.mp h).2
  simpa only [othersOf, Finset.mem_insert, Finset.mem_singleton, not_or] using hn

lemma range_othersOf {i j : Fin (k + 2)} (hij : i ≠ j) :
    Set.range (othersOf hij) = {m | m ≠ i ∧ m ≠ j} := by
  unfold othersOf
  rw [Finset.range_orderEmbOfFin]
  ext m
  simp

theorem sideForm_others (X : Config (k + 2) k) {i j : Fin (k + 2)} (hij : i ≠ j) (m : Fin k) :
    sideForm X hij (X (othersOf hij m)) = 0 := by
  apply Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last m)
  funext r
  simp [homog]

theorem sideForm_ne_zero (X : Config (k + 2) k) (hgp : GeneralPosition X) {i j : Fin (k + 2)} (hij : i ≠ j) :
    sideForm X hij (X i) ≠ 0 ∧ sideForm X hij (X j) ≠ 0 := by
  have h (a : Fin (k+2)) (ha : ∀ m, othersOf hij m ≠ a) : sideForm X hij (X a) ≠ 0 := by
    have hi : Function.Injective (Fin.snoc (othersOf hij) a) :=
      Fin.snoc_injective_iff.mpr ⟨(Finset.orderEmbOfFin _ _).injective, by
        rintro ⟨m, hm⟩; exact ha m hm⟩
    have hn := (generalPosition_iff_orient_ne_zero (by omega) X).mp hgp _ hi
    have hv : Fin.snoc (fun m => X (othersOf hij m)) (X a) = X ∘ Fin.snoc (othersOf hij) a := by
      funext r
      refine Fin.lastCases ?_ (fun m => ?_) r <;> simp [Function.comp_def]
    simpa only [sideForm, hv, orient] using hn
  exact ⟨h i (fun m => (othersOf_ne hij m).1), h j (fun m => (othersOf_ne hij m).2)⟩

/-- Laplace coefficients; unlike a nonzero normal this exists also in dimension zero. -/
lemma sideForm_affine_repr (X : Config (k + 2) k) {i j : Fin (k + 2)} (hij : i ≠ j) :
    ∃ (a : Fin k → ℝ) (b : ℝ), ∀ y, sideForm X hij y = a ⬝ᵥ y + b := by
  let M := homog (Fin.snoc (fun m => X (othersOf hij m)) (0 : Fin k → ℝ))
  let c (r : Fin (k+1)) := (-1 : ℝ) ^ (k + (r : ℕ)) *
    (M.submatrix (Fin.last k).succAbove r.succAbove).det
  refine ⟨fun r => c r.succ, c 0, ?_⟩
  intro y
  unfold sideForm
  rw [Matrix.det_succ_row _ (Fin.last k)]
  have hm (r : Fin (k+1)) :
      (homog (Fin.snoc (fun m => X (othersOf hij m)) y)).submatrix
        (Fin.last k).succAbove r.succAbove = M.submatrix (Fin.last k).succAbove r.succAbove := by
    ext u v
    simp [M, homog, Matrix.submatrix, Fin.succAbove_last]
  simp_rw [hm]
  rw [Fin.sum_univ_succ]
  simp [homog, c, dotProduct, mul_assoc, mul_left_comm, mul_comm, add_comm]

theorem sideForm_affine (X : Config (k + 2) k) (hk : 0 < k) (hgp : GeneralPosition X) {i j : Fin (k + 2)}
    (hij : i ≠ j) :
    ∃ (a : Fin k → ℝ) (b : ℝ), a ≠ 0 ∧ ∀ y, sideForm X hij y = a ⬝ᵥ y + b := by
  obtain ⟨a, b, hab⟩ := sideForm_affine_repr X hij
  refine ⟨a, b, ?_, hab⟩
  intro hz
  have h0 := sideForm_others X hij ⟨0, hk⟩
  have hi := (sideForm_ne_zero X hgp hij).1
  simp only [hab, hz, zero_dotProduct, zero_add] at h0 hi
  exact hi h0

theorem circuit_side_relation (X : Config (k + 2) k) {i j : Fin (k + 2)} (hij : i ≠ j) :
    cellCircuit X i * sideForm X hij (X i) + cellCircuit X j * sideForm X hij (X j) = 0 := by
  classical
  obtain ⟨a, b, hab⟩ := sideForm_affine_repr X hij
  have hz : ∑ m, cellCircuit X m * sideForm X hij (X m) = 0 := by
    simpa only [cellCircuit, hab, id_eq] using circuit_affine_relation X id a b
  have he : ∑ m ∈ ({i,j} : Finset (Fin (k+2))), cellCircuit X m * sideForm X hij (X m) =
      ∑ m, cellCircuit X m * sideForm X hij (X m) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro m _ hm
    have hm' : m ≠ i ∧ m ≠ j := by simpa using hm
    obtain ⟨r, rfl⟩ : m ∈ Set.range (othersOf hij) := by
      rw [range_othersOf]; exact hm'
    rw [sideForm_others, mul_zero]
  simpa [Finset.sum_pair hij] using he.trans hz

theorem splitPair_iff (X : Config (k + 2) k) (hgp : GeneralPosition X) {i j : Fin (k + 2)} (hij : i ≠ j) :
    SplitPair X hij ↔ 0 < cellCircuit X i * cellCircuit X j := by
  exact circuit_separation _ _ _ _ (cellCircuit_ne_zero X hgp i) (cellCircuit_ne_zero X hgp j)
    (sideForm_ne_zero X hgp hij).1 (circuit_side_relation X hij)

theorem supporting_iff (X : Config (k + 2) k) (hgp : GeneralPosition X) {i j : Fin (k + 2)} (hij : i ≠ j) :
    0 < sideForm X hij (X i) * sideForm X hij (X j) ↔ cellCircuit X i * cellCircuit X j < 0 := by
  have h := circuit_separation (cellCircuit X i) (-cellCircuit X j)
    (sideForm X hij (X i)) (-sideForm X hij (X j))
    (cellCircuit_ne_zero X hgp i) (neg_ne_zero.mpr (cellCircuit_ne_zero X hgp j))
    (sideForm_ne_zero X hgp hij).1 (by simpa using circuit_side_relation X hij)
  simpa using h
end Laminar
