/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.ComplexPairs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

def pairSpectrum (n : ℕ) (σ : ℕ → ℝ) (j : Fin n) : ℝ :=
  if j.val < n/2 then σ j.val else if n-n/2 ≤ j.val then -σ (n-1-j.val) else 0

def pairEigenvector {n : ℕ} (j : Fin n) : Fin n → ℂ :=
  if hp : j.val < n/2 then pairVector ⟨j.val,hp⟩ (-1)
  else if hn : n-n/2 ≤ j.val then pairVector ⟨n-1-j.val,by have := j.isLt; omega⟩ 1
  else Pi.single ⟨2*(n/2),by have := j.isLt; omega⟩ 1

lemma pairSpectrum_antitone {n : ℕ} (σ : ℕ → ℝ)
    (hs : ∀ a, a<n/2 → 0≤σ a)
    (ho : ∀ a b, a≤b → b<n/2 → σ b≤σ a) : Antitone (pairSpectrum n σ) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hij' : i.val≤j.val := hij
  simp only [pairSpectrum]
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals first
    | exact ho _ _ hij' (by omega)
    | exact neg_le_neg (ho _ _ (by omega) (by omega))
    | exact le_trans (neg_nonpos.mpr (hs _ (by omega))) (hs _ (by omega))
    | exact hs _ (by omega)
    | exact neg_nonpos.mpr (hs _ (by omega))
    | exact le_refl _
    | omega

lemma pairVector_single_inner {n : ℕ} (a : Fin (n/2)) (ε : ℝ)
    (h : 2*(n/2)<n) :
    dotProduct (star (pairVector a ε)) (Pi.single ⟨2*(n/2),h⟩ 1) = 0 := by
  have he : pairEven a ≠ ⟨2*(n/2),h⟩ := by
    intro hh; have := congrArg Fin.val hh; have := a.isLt; dsimp [pairEven] at *; omega
  have ho : pairOdd a ≠ ⟨2*(n/2),h⟩ := by
    intro hh; have := congrArg Fin.val hh; have := a.isLt; dsimp [pairOdd] at *; omega
  simp [dotProduct_single_one,pairVector,Pi.single_apply,he,ho,Ne.symm he,Ne.symm ho]

lemma single_pairVector_inner {n : ℕ} (a : Fin (n/2)) (ε : ℝ)
    (h : 2*(n/2)<n) :
    dotProduct (star (Pi.single ⟨2*(n/2),h⟩ (1:ℂ) : Fin n → ℂ)) (pairVector a ε) = 0 := by
  rw [Matrix.star_dotProduct, pairVector_single_inner, star_zero]

lemma pairEigenvector_inner {n : ℕ} (i j : Fin n) :
    dotProduct (star (pairEigenvector i)) (pairEigenvector j) = if i=j then 1 else 0 := by
  classical
  have hi := i.isLt
  have hj := j.isLt
  simp only [pairEigenvector]
  split_ifs <;> try simp only [pairVector_inner,pairVector_single_inner,single_pairVector_inner]
  all_goals try simp only [star_single_one,single_one_dotProduct,Pi.single_eq_same]
  all_goals (try split_ifs) <;> norm_num at * <;> simp_all only [Fin.ext_iff] <;> omega

lemma pairEigenvector_eigen {n : ℕ} (σ : ℕ → ℝ) (j : Fin n) :
    (hermitianize (pairBlock n σ)).mulVec (pairEigenvector j) =
      (pairSpectrum n σ j : ℂ) • pairEigenvector j := by
  have hj := j.isLt
  unfold pairEigenvector pairSpectrum
  split_ifs with hp hn
  · simpa using pairVector_eigen σ ⟨j.val,hp⟩ (-1) (by norm_num)
  · simpa using pairVector_eigen σ ⟨n-1-j.val,by omega⟩ 1 (by norm_num)
  · have hlast : 2*(n/2)+1=n := by omega
    have hz (i : Fin n) : pairBlock n σ i ⟨2*(n/2),by omega⟩ = 0 := by
      have h := Layer6.pair_mul_last (1 : Matrix (Fin n) (Fin n) ℝ) σ i
        ⟨2*(n/2),by omega⟩ (by simp) hlast
      simpa using h
    funext i
    simp [hermitianize,complexify,Matrix.mulVec_single_one,Matrix.col_apply,hz]

def pairEigenframe (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j => pairEigenvector j i

lemma pairEigenframe_unitary (n : ℕ) : (pairEigenframe n)ᴴ * pairEigenframe n = 1 := by
  ext i j
  change dotProduct (star (pairEigenvector i)) (pairEigenvector j) = _
  rw [pairEigenvector_inner,Matrix.one_apply]

lemma pairEigenframe_eigen (n : ℕ) (σ : ℕ → ℝ) :
    hermitianize (pairBlock n σ) * pairEigenframe n =
      pairEigenframe n * Matrix.diagonal (fun j => (pairSpectrum n σ j : ℂ)) := by
  ext i j
  rw [Matrix.mul_diagonal]
  have h := congrFun (pairEigenvector_eigen σ j) i
  simpa [pairEigenframe,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.mul_diagonal,
    Pi.smul_apply,smul_eq_mul,mul_comm] using h

end CyclicPoint.Layer8
