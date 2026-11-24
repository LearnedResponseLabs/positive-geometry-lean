/- SPDX-License-Identifier: Apache-2.0
Sorted-subset identification of the star-first principal compound block. -/
import CyclicPoint.Layer1.Edges
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer1
variable {n r k : ℕ}
def starSubset (I : Bases n r) : Bases (n+1) (r+1) :=
  ⟨insert 0 (I.1.image Fin.succ), by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Fin.succ_injective n),I.2]
    simp⟩

lemma indexStar (I : Bases n r) :
    TP.index (starSubset I) = Fin.cons 0 (fun a => (TP.index I a).succ) := by
  apply (Finset.orderEmbOfFin_unique (starSubset I).2 _ _).symm
  · intro a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [starSubset]
    · simp only [Fin.cons_succ, starSubset, Finset.mem_insert]
      right
      exact Finset.mem_image_of_mem _ (I.1.orderIsoOfFin I.2 i).property
  · intro a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · intro h; exact False.elim ((lt_irrefl _) h)
    · intro _; simp
    · intro h; exact False.elim ((Fin.not_lt_zero _) h)
    · intro h
      simp only [Fin.cons_succ, Fin.succ_lt_succ_iff]
      exact (I.1.orderEmbOfFin I.2).strictMono (Fin.succ_lt_succ_iff.mp h)

lemma starExchange (I J : Bases n r) (h : exchange I J) :
    exchange (starSubset I) (starSubset J) := by
  have hh : (starSubset I).1 \ (starSubset J).1 = (I.1 \ J.1).image Fin.succ := by
    ext z
    refine Fin.cases ?_ (fun i => ?_) z
    · simp [starSubset]
    · simp [starSubset, Finset.mem_sdiff, Finset.mem_image, Fin.succ_inj]
  unfold exchange
  rw [hh, Finset.card_image_of_injective _ (Fin.succ_injective n)]
  exact h

lemma starCompound (I J : Bases n r) :
    compound (signMatrix (n+1)) (starSubset I) (starSubset J) =
      (starBorder ((signMatrix n).submatrix (TP.index I) (TP.index J))
        (fun _ => 1) (fun _ => 1)).det := by
  unfold compound
  rw [indexStar,indexStar]
  congr 1
  ext a b
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
    simp [Matrix.submatrix_apply, starBorder, signMatrix]

theorem oddStrictEdge (hk : Even k) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (I J : Bases n (k+1)) (h : exchange I J) :
    0 < contracted (weightedSign s) s I J := by
  change 0 < contracted (weightedSign s) (distinguished s) I J
  rw [oddFactorization, ← starCompound]
  apply mul_pos (mul_pos (scalePositive s hs I) (scalePositive s hs J))
  exact strictEdge (by simpa [Nat.add_assoc] using hk.add (show Even 2 from ⟨1,rfl⟩))
    (by omega) _ _ (starExchange I J h)
end CyclicPoint.Layer1
