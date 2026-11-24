/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.Pfaffian.Sequence
import Mathlib.LinearAlgebra.Determinant
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {R α M : Type*} [CommRing R]

lemma pairingRec_zero01 {n : ℕ} (A : α → α → R) (hA : ∀ x, A x x = 0)
    (v : Fin (n+2) → α) (hv : v 0 = v 1) : pairingRec A v = 0 := by
  cases n with
  | zero => simpa [pairingRec, Fin.sum_univ_succ, hv] using hA (v 1)
  | succ n =>
    cases n with
    | zero => simp [pairingRec]
    | succ n =>
      rw [pairingRec_twoRow]
      simp only [hv, hA, zero_mul, zero_add]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      rw [mul_comm (A (v 1) (v j.succ.succ.succ))]
      simp

variable [AddCommGroup M] [Module R M]

/-- Extend an alternating tail to a fully alternating form, using its diagonal vanishing. -/
def uncurryAlt {n : ℕ} (H : M →ₗ[R] M [⋀^Fin (n+1)]→ₗ[R] R)
    (hd : ∀ x w, H x (Matrix.vecCons x w) = 0) : M [⋀^Fin (n+2)]→ₗ[R] R where
  toMultilinearMap := (AlternatingMap.toMultilinearMapLM.comp H).uncurryLeft
  map_eq_zero_of_eq' := by
    have hz (v : Fin (n+2) → M) (j : Fin (n+1)) (hv : v 0 = v j.succ) :
        H (v 0) (Fin.tail v) = 0 := by
      rw [← j.insertNth_self_removeNth (Fin.tail v), (H (v 0)).map_insertNth]
      change (-1 : ℤ)^j.val • H (v 0) (Matrix.vecCons (v j.succ) _) = 0
      rw [← hv, hd, smul_zero]
    intro v i j hv hij
    change H (v 0) (Fin.tail v) = 0
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact hz v j hv
    | succ i =>
      cases j using Fin.cases with
      | zero => exact hz v i hv.symm
      | succ j => exact (H (v 0)).map_eq_zero_of_eq _ hv (fun he => hij (congrArg Fin.succ he))

lemma uncurryAlt_apply {n : ℕ} (H : M →ₗ[R] M [⋀^Fin (n+1)]→ₗ[R] R)
    (hd) (v : Fin (n+2) → M) : uncurryAlt H hd v = H (v 0) (Fin.tail v) := rfl

/-- The pairing recursion is multilinear and alternating for any alternating bilinear form. -/
theorem pairingRec_exists_form (b : M →ₗ[R] M →ₗ[R] R) (hb : ∀ x, b x x = 0) (m : ℕ) :
    ∃ F : M [⋀^Fin (2*m)]→ₗ[R] R, ∀ v, F v = pairingRec (fun x y => b x y) v := by
  induction m with
  | zero => exact ⟨AlternatingMap.constOfIsEmpty R M (Fin 0) (1 : R), fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨G, hG⟩ := ih
    let H : M →ₗ[R] M [⋀^Fin (2*m+1)]→ₗ[R] R :=
      { toFun := fun x => AlternatingMap.alternatizeUncurryFin ((b x).smulRight G)
        map_add' := by
          intro x y
          ext v
          simp [AlternatingMap.alternatizeUncurryFin_apply, add_smul,
            Finset.sum_add_distrib, smul_add]
        map_smul' := by
          intro c x
          ext v
          simp only [AlternatingMap.alternatizeUncurryFin_apply, map_smul,
            LinearMap.smul_apply, LinearMap.smulRight_apply, AlternatingMap.smul_apply,
            smul_eq_mul, RingHom.id_apply, Int.cast_pow, Int.cast_neg, Int.cast_one]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring }
    have hH (v : Fin (2*m+2) → M) :
        H (v 0) (Fin.tail v) = pairingRec (fun x y => b x y) v := by
      change AlternatingMap.alternatizeUncurryFin ((b (v 0)).smulRight G) (Fin.tail v) = _
      simp only [AlternatingMap.alternatizeUncurryFin_apply,
        LinearMap.smulRight_apply, AlternatingMap.smul_apply, hG, pairingRec,
        Fin.tail, Fin.removeNth, Function.comp_apply, smul_eq_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one]
      apply Finset.sum_congr rfl
      intro j _
      rw [show j.removeNth (Fin.tail v) = (fun i => v (j.succAbove i).succ) from rfl]
      ring
    have hd (x : M) (w : Fin (2*m) → M) : H x (Matrix.vecCons x w) = 0 := by
      have h := hH (Matrix.vecCons x (Matrix.vecCons x w))
      change H x (Matrix.vecCons x w) = _ at h
      rw [h]
      exact pairingRec_zero01 _ hb _ (by simp)
    let e : Fin (2*m+2) ≃ Fin (2*(m+1)) := finCongr (by omega)
    refine ⟨(uncurryAlt H hd).domDomCongr e, ?_⟩
    intro v
    change H (v (e 0)) (Fin.tail (v ∘ e)) = _
    exact (hH (v ∘ e)).trans (pairingRec_cast (by omega) _ v)
end PG.LinearAlgebra
