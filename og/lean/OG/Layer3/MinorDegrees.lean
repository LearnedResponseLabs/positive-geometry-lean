/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

def incidence {N : ℕ} (x : Fin N) (e : SkewVar N) : ℕ :=
  if e.val.1=x ∨ e.val.2=x then 1 else 0

theorem incidence_weight {N : ℕ} (x : Fin N) (b : SkewVar N →₀ ℕ) :
    Finsupp.weight (incidence x) b = vdeg b x := by
  classical
  rw [Finsupp.weight_apply,Finsupp.sum_fintype]
  unfold vdeg
  · apply Finset.sum_congr rfl
    intro e _
    simp only [incidence,smul_eq_mul]
    split_ifs <;> simp
  · intro e
    simp

theorem entry_homogeneous {N : ℕ} (x i j : Fin N) :
    IsWeightedHomogeneous (incidence x) (genericSkew N i j)
      ((if i=x then 1 else 0)+(if j=x then 1 else 0)) := by
  classical
  by_cases hij : i < j
  · rw [genericSkew,dif_pos hij]
    have he : incidence x (⟨(i,j),hij⟩ : SkewVar N) =
        (if i=x then 1 else 0)+(if j=x then 1 else 0) := by
      have hne : i≠j := ne_of_lt hij
      simp only [incidence]
      split_ifs <;> simp_all
    rw [← he]
    exact isWeightedHomogeneous_X ℤ (incidence x) _
  · by_cases hji : j < i
    · rw [genericSkew,dif_neg hij,dif_pos hji]
      have he : incidence x (⟨(j,i),hji⟩ : SkewVar N) =
          (if i=x then 1 else 0)+(if j=x then 1 else 0) := by
        have hne : j≠i := ne_of_lt hji
        simp only [incidence]
        split_ifs <;> simp_all
      rw [← he]
      exact (weightedHomogeneousSubmodule ℤ (incidence x) _).neg_mem
        (isWeightedHomogeneous_X ℤ (incidence x) (⟨(j,i),hji⟩ : SkewVar N))
    · rw [genericSkew,dif_neg hij,dif_neg hji]
      exact isWeightedHomogeneous_zero _ _ _

theorem sum_embedding_indicator {N k : ℕ} (R : Finset (Fin N)) (hR : R.card=k)
    (x : Fin N) :
    (∑ i : Fin k, if R.orderEmbOfFin hR i=x then 1 else 0) = if x∈R then 1 else 0 := by
  classical
  have he : (∑ i : Fin k, if R.orderEmbOfFin hR i=x then 1 else 0) =
      ∑ y ∈ R, if y=x then 1 else 0 := by
    rw [← Finset.sum_attach R (fun y => if y=x then (1:ℕ) else 0)]
    exact Fintype.sum_equiv (R.orderIsoOfFin hR).toEquiv _ _ (fun _ => rfl)
  rw [he]
  simp

theorem minor_degree_profile (N : ℕ) (rows cols : Finset (Fin N)) (h : rows.card=cols.card) :
    ∀ b∈(minorRC (genericSkew N) rows cols).support,∀ x : Fin N,
      vdeg b x=(if x∈rows then 1 else 0)+(if x∈cols then 1 else 0) := by
  classical
  intro b hb x
  rw [minorRC,dif_pos h.symm] at hb
  have hh : IsWeightedHomogeneous (incidence x)
      ((genericSkew N).submatrix (rows.orderEmbOfFin rfl) (cols.orderEmbOfFin h.symm)).det
      ((if x∈rows then 1 else 0)+(if x∈cols then 1 else 0)) := by
    rw [Matrix.det_apply]
    apply IsWeightedHomogeneous.sum
    intro s _
    have he : (∑ i : Fin rows.card,
        ((if rows.orderEmbOfFin rfl (s i)=x then 1 else 0)+
          (if cols.orderEmbOfFin h.symm i=x then 1 else 0))) =
          (if x∈rows then 1 else 0)+(if x∈cols then 1 else 0) := by
      rw [Finset.sum_add_distrib,Equiv.sum_comp s (fun i => if rows.orderEmbOfFin rfl i=x then (1:ℕ) else 0),
        sum_embedding_indicator rows rfl x,sum_embedding_indicator cols h.symm x]
    rw [← he]
    have hp := IsWeightedHomogeneous.prod Finset.univ
      (fun i : Fin rows.card => genericSkew N (rows.orderEmbOfFin rfl (s i)) (cols.orderEmbOfFin h.symm i))
      (fun i => (if rows.orderEmbOfFin rfl (s i)=x then 1 else 0)+
        (if cols.orderEmbOfFin h.symm i=x then 1 else 0))
      (fun i _ => entry_homogeneous x _ _)
    change IsWeightedHomogeneous (incidence x) ((s.sign : ℤ) • _) _
    exact (weightedHomogeneousSubmodule ℤ (incidence x) _).smul_mem _ hp
  rw [← incidence_weight]
  exact hh (MvPolynomial.mem_support_iff.mp hb)

end OG.Layer3
