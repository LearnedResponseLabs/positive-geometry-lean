/- SPDX-License-Identifier: Apache-2.0
   A checked intermediate step toward the still-open full minor expansion. -/
import OG.Layer3.FacetDegrees
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

noncomputable def processedMatrix {N : ℕ} (sel : Fin N → Col N) (D : Finset (Fin N)) :
    Matrix (Fin N) (Fin N) (MvPolynomial (SkewVar N) ℤ) := fun r c =>
  if (sel c).1∈D then
    if (sel c).2.val=0 then unitColumn (sel c).1 r else genericSkew N r (sel c).1
  else lift (genericSkew N) r (sel c)

theorem processed_step {N : ℕ} (sel : Fin N → Col N) (hinj : Function.Injective sel)
    (D : Finset (Fin N)) (x u v : Fin N) (hx : x∉D)
    (hu : sel u=(x,0)) (hv : sel v=(x,1)) :
    (processedMatrix sel D).det=(-2)*(processedMatrix sel (insert x D)).det := by
  classical
  have huv : u≠v := by
    intro he
    have hh := congrArg (fun c : Col N => c.2.val) (hu.symm.trans ((congrArg sel he).trans hv))
    norm_num at hh
  have heq : ((processedMatrix sel D).updateCol u (unitColumn x)).updateCol v
      (fun r => genericSkew N r x)=processedMatrix sel (insert x D) := by
    ext r c
    by_cases hcv : c=v
    · subst c
      simp [processedMatrix,hv,hx]
    · by_cases hcu : c=u
      · subst c
        simp [processedMatrix,hu,hx,hcv]
      · have hne : (sel c).1≠x := by
          intro hh
          rcases label_cases sel x c hh with hh|hh
          · exact hcu (hinj (hh.trans hu.symm))
          · exact hcv (hinj (hh.trans hv.symm))
        simp [processedMatrix,hcu,hcv,hne]
  have hred := pair_column_reduction (processedMatrix sel D) u v huv
    (unitColumn x) (fun r => genericSkew N r x)
    (fun r => by simp [processedMatrix,hu,hx,lift,unitColumn])
    (fun r => by simp [processedMatrix,hv,hx,lift,unitColumn])
  rw [heq] at hred
  exact hred

theorem processed_factor {N : ℕ} (sel : Fin N → Col N) (hinj : Function.Injective sel)
    (D : Finset (Fin N)) (hfull : ∀ x∈D,(∃ u,sel u=(x,0)) ∧ ∃ v,sel v=(x,1)) :
    (selectionMatrix sel).det=(-2)^D.card*(processedMatrix sel D).det := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,pow_zero,one_mul]
    congr 1
  | @insert x D hx ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hfull x (Finset.mem_insert_self x D)
    have hrest : ∀ y∈D,(∃ u,sel u=(y,0)) ∧ ∃ v,sel v=(y,1) := by
      intro y hy
      exact hfull y (Finset.mem_insert_of_mem hy)
    rw [ih hrest,processed_step sel hinj D x u v hx hu hv,Finset.card_insert_of_notMem hx,pow_succ]
    ring

end OG.Layer3
