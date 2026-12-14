/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsStellar
import Laminar.CellSides
noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {n k : ℕ}

lemma forms_generic_update (X : Config n k) (x : Fin k → ℝ) (hx : Generic X x)
    (f : Fin (k + 1) → Fin n) (hf : Function.Injective f) (i : Fin (k + 1)) :
    (homog (Function.update (X ∘ f) i x)).det ≠ 0 := by
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap i (Fin.last k)
  let s : Fin k → Fin n := fun j => f (σ j.castSucc)
  have hs : Function.Injective s := hf.comp (σ.injective.comp (Fin.castSucc_injective _))
  have he : Function.update (X ∘ f) i x ∘ σ = Fin.snoc (α := fun _ => Fin k → ℝ) (X ∘ s) x := by
    funext j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [σ]
    · have hn : σ l.castSucc ≠ i := by
        intro he
        have := congrArg σ he
        simp [σ] at this
      simp [Function.comp_def, hn, s]
  have h := hx s hs
  rw [← he, forms_det_perm] at h
  exact (mul_ne_zero_iff.mp h).2

lemma forms_update_label_injective {m : ℕ} (f : Fin (k + 1) → Fin m)
    (hf : Function.Injective f) (a : Fin m) (ha : ∀ i, f i ≠ a) (i : Fin (k + 1)) :
    Function.Injective (Function.update f i a) := by
  intro j l h
  by_cases hj : j = i
  · subst j
    by_cases hl : l = i
    · exact hl.symm
    · simp only [Function.update_self, Function.update_of_ne hl] at h
      exact False.elim (ha l h.symm)
  by_cases hl : l = i
  · subst l
    simp only [Function.update_self, Function.update_of_ne hj] at h
    exact False.elim (ha j h)
  simpa only [Function.update_of_ne hj, Function.update_of_ne hl] using hf (by simpa [hj, hl] using h)

lemma forms_update_comp (X : Config n k) (f : Fin (k + 1) → Fin n) (i : Fin (k + 1)) (a : Fin n) :
    Function.update (X ∘ f) i (X a) = X ∘ Function.update f i a := by
  funext j
  by_cases h : j = i <;> simp [h, Function.comp_def]

lemma forms_update_succ_cycle (X : Config (k + 2) k) (i : Fin (k + 1)) :
    Function.update (X ∘ Fin.succ) i (X 0) = (X ∘ i.succ.succAbove) ∘ i.cycleRange := by
  funext j
  by_cases h : j = i
  · subst j; simp [Fin.succAbove]
  rw [Function.update_of_ne h]
  simp only [Function.comp_apply]
  congr 1
  apply Fin.ext
  rcases lt_or_gt_of_ne h with hj | hj
  · have hc := Fin.coe_cycleRange_of_lt hj
    simp only [Fin.succAbove]
    split_ifs with hh
    · simpa using hc.symm
    · have : (i.cycleRange j).val < i.val + 1 := by omega
      exact False.elim (hh (by simpa using this))
  · rw [Fin.cycleRange_of_gt hj, Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast hj)]
end Laminar
