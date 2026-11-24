/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Optimization
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5
namespace CyclicPoint.Layer6

lemma participation_signed {ι : Type*} (F : Finset ι) (p : ι → ℝ) (hF : F.Nonempty)
    (hs : 0 < PG.squares F p) : PG.participation F p ≤ F.card ∧
    (PG.participation F p = F.card ↔ PG.ConstantOn F p) := by
  have hn : 0 < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hv := PG.varianceIdentity F p hF
  have hnn : 0 ≤ ∑ i ∈ F, (p i - PG.mean F p)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hl : (PG.total F p)^2 / F.card ≤ PG.squares F p := by rw [hv.1] at hnn; linarith
  have hb : (PG.total F p)^2 ≤ (F.card : ℝ)*PG.squares F p := by
    nlinarith [(div_le_iff₀ hn).mp hl]
  constructor
  · exact (div_le_iff₀ hs).mpr hb
  · rw [PG.participation, div_eq_iff hs.ne', ← hv.2, hv.1]
    constructor
    · intro he
      apply sub_eq_zero.mpr
      apply (eq_div_iff hn.ne').mpr
      nlinarith
    · intro he
      have ht := (eq_div_iff hn.ne').mp (sub_eq_zero.mp he)
      nlinarith

lemma karp_one_positive (n : ℕ) : PositiveMaximal (karp 1 n) := by
  intro I
  simp [plucker, karp, Matrix.det_fin_one]

lemma karp_one_part {n : ℕ} (hn : 1≤n) : part (karp 1 n) = n := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have he : karp 1 n = fun (_ : Fin 1) (_ : Fin n) => (1:ℝ) := by
    ext a j
    simp [karp, show a.val=0 by have := a.isLt; omega]
  rw [he, rankOnePart]
  simpa using PG.uniformPart (Finset.univ : Finset (Fin n)) (fun _ => (1:ℝ))
    Finset.univ_nonempty 1 one_ne_zero (by simp)

lemma rankOne_max {n : ℕ} (hn : 1≤n) (X : Matrix (Fin 1) (Fin n) ℝ) (hX : FullRowRank X) :
    part X ≤ cyclicValue 1 n ∧ (part X=cyclicValue 1 n ↔ SamePlane X (karp 1 n)) := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hrep : X = fun (_ : Fin 1) j => X 0 j := by ext a j; congr 1; exact Subsingleton.elim _ _
  have hs : 0 < PG.squares Finset.univ (X 0) := by
    have hg := gram_pos X hX
    simpa [PG.squares, Matrix.det_fin_one, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hg
  have hp : part X = PG.participation Finset.univ (X 0) := by
    conv_lhs => rw [hrep]
    exact rankOnePart _
  have hb := participation_signed Finset.univ (X 0) Finset.univ_nonempty hs
  have hv : cyclicValue 1 n = n := by simp [cyclicValue]
  rw [hv]
  refine ⟨by simpa [← hp] using hb.1, ?_⟩
  constructor
  · intro he
    have he' : PG.participation Finset.univ (X 0) = (Finset.univ : Finset (Fin n)).card := by
      simpa [hp] using he
    obtain ⟨c,hc⟩ := hb.2.mp he'
    have hc0 : c ≠ 0 := by
      intro hz
      have hx : ∀ j, X 0 j=0 := fun j => (hc j (Finset.mem_univ j)).trans hz
      simp [PG.squares, hx] at hs
    have hK := positive_fullRank _ hn (karp_one_positive n)
    apply samePlane_of_plucker X (karp 1 n) hX hK c hc0
    intro I
    simp [plucker, Matrix.det_fin_one, Matrix.submatrix_apply, karp,
      hc _ (Finset.mem_univ _)]
  · intro he
    rw [samePlane_part X (karp 1 n) hX (positive_fullRank _ hn (karp_one_positive n)) he,
      karp_one_part hn]
end CyclicPoint.Layer6
