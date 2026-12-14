/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Algebra
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem genericSkew_isSkew (N : ℕ) : IsSkew (genericSkew N) := by
  constructor
  · ext i j
    simp only [Matrix.transpose_apply,Matrix.neg_apply,genericSkew]
    split_ifs <;> simp_all <;> omega
  · intro i
    simp [genericSkew]

theorem eval_genericSkew {R : Type*} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (hA : IsSkew A) :
    (genericSkew N).map (MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij : SkewVar N => A ij.val.1 ij.val.2)) = A := by
  ext i j
  have hij : A j i = -A i j := congrFun (congrFun hA.1 i) j
  simp only [Matrix.map_apply,genericSkew]
  split_ifs with h h'
  · simp
  · simp [hij]
  · have he : i = j := by omega
    subst j
    simp [hA.2]

theorem map_lift {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (f : R →+* S) (A : Matrix (Fin N) (Fin N) R) : (lift A).map f = lift (A.map f) := by
  ext i j
  simp only [Matrix.map_apply,lift]
  split_ifs <;> simp

theorem map_plucker {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (f : R →+* S) (M : Matrix (Fin N) (Col N) R) (I : Finset (Fin (2*N))) :
    f (plucker M I) = plucker (M.map f) I := by
  unfold plucker
  split_ifs
  · rw [RingHom.map_det]
    rfl
  · exact f.map_zero

theorem complement_of_generic {R : Type*} [CommRing R] {N : ℕ}
    (hgeneric : ∀ I : TP.Subset (2*N) N,
      plucker (lift (genericSkew N)) I.val = plucker (lift (genericSkew N)) I.valᶜ)
    (A : Matrix (Fin N) (Fin N) R) (hA : IsSkew A) (I : TP.Subset (2*N) N) :
    plucker (lift A) I.val = plucker (lift A) I.valᶜ := by
  let f := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij : SkewVar N => A ij.val.1 ij.val.2)
  have hh := congrArg f (hgeneric I)
  simpa only [map_plucker,map_lift,f,eval_genericSkew A hA] using hh

end OG.L1
