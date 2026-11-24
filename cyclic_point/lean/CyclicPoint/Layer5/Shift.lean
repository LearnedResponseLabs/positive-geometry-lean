/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.ShiftMinors
import CyclicPoint.Layer5.Collision
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer5
variable {n q k : ℕ}

lemma sum_rotate (f : Finset (Fin n) → ℝ) :
    (∑ I ∈ bases n k, f (rotateSet I)) = ∑ I ∈ bases n k, f I := by
  apply Finset.sum_equiv (finRotate n).finsetCongr
  · intro I
    simp [bases, Finset.mem_powersetCard, Equiv.finsetCongr]
  · intro I _
    rfl

theorem part_twistedShift (X : Matrix (Fin k) (Fin n) ℝ) : part (twistedShift X) = part X := by
  unfold part PG.participation PG.total PG.squares
  simp_rw [maxMinor_twShift]
  rw [sum_rotate (TP.maxMinor X), sum_rotate (fun I => TP.maxMinor X I ^ 2)]

def shiftLinear (n k : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v j := (if j.val+1 = n then (-1 : ℝ)^(k-1) else 1) * v (finRotate n j)
  map_add' := by intros; ext j; simp [mul_add]
  map_smul' := by intros; ext j; simp [mul_left_comm]

lemma shift_factor_ne_zero (j : Fin n) :
    (if j.val+1 = n then (-1 : ℝ)^(k-1) else 1) ≠ 0 := by
  split_ifs <;> simp

lemma shiftLinear_injective (n k : ℕ) : Function.Injective (shiftLinear n k) := by
  intro x y h
  funext j
  obtain ⟨i,rfl⟩ := (finRotate n).surjective j
  exact mul_left_cancel₀ (shift_factor_ne_zero (k:=k) i) (congrFun h i)

theorem samePlane_twistedShift (X Y : Matrix (Fin k) (Fin n) ℝ) :
    SamePlane (twistedShift X) (twistedShift Y) ↔ SamePlane X Y := by
  have he (A : Matrix (Fin k) (Fin n) ℝ) :
      Submodule.span ℝ (Set.range (twistedShift A)) =
        Submodule.map (shiftLinear n k) (Submodule.span ℝ (Set.range A)) := by
    rw [Submodule.map_span]
    exact congrArg (Submodule.span ℝ) (Set.range_comp (shiftLinear n k) (fun i => A i))
  rw [SamePlane, he, he]
  exact (Submodule.map_injective_of_injective (shiftLinear_injective n k)).eq_iff

lemma twistedShift_surjective : Function.Surjective (@twistedShift n k) := by
  intro X
  let Y : Matrix (Fin k) (Fin n) ℝ := fun a j =>
    (if ((finRotate n).symm j).val+1 = n then (-1 : ℝ)^(k-1) else 1)⁻¹ * X a ((finRotate n).symm j)
  refine ⟨Y, ?_⟩
  ext a j
  simp only [twistedShift, Y, Equiv.symm_apply_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (shift_factor_ne_zero (k:=k) j), one_mul]

lemma part_iterate (X : Matrix (Fin k) (Fin n) ℝ) (r : ℕ) : part (twistedShift^[r] X) = part X := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', part_twistedShift, ih]

lemma samePlane_iterate (X Y : Matrix (Fin k) (Fin n) ℝ) (r : ℕ) :
    SamePlane (twistedShift^[r] X) (twistedShift^[r] Y) ↔ SamePlane X Y := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', samePlane_twistedShift, ih]

lemma shift_partial (X : Matrix (Fin k) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n) (a : Fin k) (j : Fin n) :
    (twistedShift^[r] X) a j =
      if h : j.val+r < n then X a ⟨j.val+r,h⟩
      else ((-1 : ℝ)^(k-1)) * X a ⟨j.val+r-n,by omega⟩ := by
  induction r generalizing j with
  | zero => simp [j.isLt]
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    change (if j.val+1 = n then (-1 : ℝ)^(k-1) else 1) *
      (twistedShift^[r] X) a (finRotate n j) = _
    rw [ih (by omega)]
    have hv := val_finRotate j
    by_cases hj : j.val+1 = n
    · rw [if_pos hj] at hv ⊢
      have h1 : (finRotate n j).val+r < n := by omega
      have h2 : ¬ j.val+(r+1) < n := by omega
      rw [dif_pos h1, dif_neg h2]
      congr 2
      apply Fin.ext
      dsimp
      omega
    · rw [if_neg hj] at hv ⊢
      rw [one_mul]
      by_cases h : j.val+(r+1) < n
      · rw [dif_pos h, dif_pos (by omega)]
        congr 1
        apply Fin.ext
        dsimp
        omega
      · rw [dif_neg h, dif_neg (by omega)]
        congr 2
        apply Fin.ext
        dsimp
        omega

theorem twistedShift_iterate (X : Matrix (Fin k) (Fin n) ℝ) :
    twistedShift^[n] X = ((-1 : ℝ)^(k-1)) • X := by
  ext a j
  rw [shift_partial X n (le_refl n) a j, dif_neg (by omega)]
  simp

theorem collision_seam (D : OrderedBlocks n q) (r : ℕ) (hk : 2 ≤ k) (hkq : k ≤ q) :
    ∃ X₀ : Matrix (Fin k) (Fin n) ℝ, SeamCell D r X₀ ∧
      ∀ X, SeamCell D r X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀) := by
  obtain ⟨Y,hY,hopt⟩ := collision D hk hkq
  obtain ⟨X₀,hX₀⟩ := (twistedShift_surjective (n:=n) (k:=k)).iterate r Y
  refine ⟨X₀, by simpa only [SeamCell, hX₀] using hY, fun X hX => ?_⟩
  have hh := hopt (twistedShift^[r] X) hX
  rw [← hX₀, part_iterate, part_iterate, samePlane_iterate] at hh
  exact hh
end CyclicPoint.Layer5
