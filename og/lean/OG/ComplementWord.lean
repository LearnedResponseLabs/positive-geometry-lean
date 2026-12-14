/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ComplementSigns
import OG.ComplementBlocks
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators
namespace OG.L1

theorem append_full_range {N : ℕ} (f g : Fin N → Fin (2*N))
    (hf : Function.Injective f) (hg : Function.Injective g) (hne : ∀ i j, f i ≠ g j) :
    Finset.univ.image (Fin.append f g) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injective _ (Fin.append_injective_iff.mpr ⟨hf,hg,hne⟩)]
  simp [Nat.two_mul]

def augmentedLinear {R : Type*} [CommRing R] {N : ℕ}
    (U V : Matrix (Fin N) (Fin (2*N)) R) : Matrix (Fin (N+N)) (Fin (2*N)) R :=
  Matrix.submatrix (Sum.elim U V) finSumFinEquiv.symm id

theorem append_block_det {R : Type*} [CommRing R] {N : ℕ}
    (U V : Matrix (Fin N) (Fin (2*N)) R) (f g : Fin N → Fin (2*N))
    (hf : Function.Injective f) (hg : Function.Injective g) (hne : ∀ i j, f i ≠ g j) :
    (Matrix.fromBlocks (U.submatrix id f) (U.submatrix id g) (V.submatrix id f) (V.submatrix id g)).det =
      (wordSign (Fin.append f g) : R) * TP.maxMinor (augmentedLinear U V) Finset.univ := by
  have he : Matrix.fromBlocks (U.submatrix id f) (U.submatrix id g) (V.submatrix id f) (V.submatrix id g) =
      ((augmentedLinear U V).submatrix id (Fin.append f g)).submatrix finSumFinEquiv finSumFinEquiv := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    all_goals simp [augmentedLinear,Matrix.submatrix,Fin.append_left,Fin.append_right]
    all_goals rw [show b.addNat N = Fin.natAdd N b by apply Fin.ext; simp [Nat.add_comm],Fin.append_right]
  rw [he,Matrix.det_submatrix_equiv_self]
  exact det_word (augmentedLinear U V) (Fin.append f g) Finset.univ (by simp [Nat.two_mul])
    (Fin.append_injective_iff.mpr ⟨hf,hg,hne⟩) (append_full_range f g hf hg hne)

theorem evenWord_injective (N : ℕ) : Function.Injective (evenWord N) := by
  intro i j h
  have hh := congrArg Fin.val h
  apply Fin.ext
  dsimp [evenWord] at hh
  omega

theorem oddWord_injective (N : ℕ) : Function.Injective (oddWord N) := by
  intro i j h
  have hh := congrArg Fin.val h
  apply Fin.ext
  dsimp [oddWord] at hh
  omega

theorem even_odd_ne {N : ℕ} (i j : Fin N) : evenWord N i ≠ oddWord N j := by
  intro h
  have hh := congrArg Fin.val h
  dsimp [evenWord,oddWord] at hh
  omega

end OG.L1
