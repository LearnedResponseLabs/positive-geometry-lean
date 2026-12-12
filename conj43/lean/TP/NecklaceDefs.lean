/- Apache-2.0. Positroid combinatorics: frozen definitions only.
   Sources: Postnikov, arXiv:math/0609764 (v1), Definition 16.1, Lemmas 16.2 and 16.3,
   Remark 3.3; Galashin, arXiv:2102.13339 (v2), Section 2.1 (bounded affine permutations).
   Labels are zero-based: row `r` of a necklace is the source's `I_{r+1}`, and the
   cyclic successor of `r` is `finRotate n r`. -/
import Mathlib
import TP.Defs
import PaperLib.Combinatorics.Matroid.Positroid.DecoratedPerm
import PaperLib.Combinatorics.Matroid.Positroid.GrassmannPositroid

namespace TP

variable {n : ℕ}

/-- Position of `i` in the cyclic order `r <_r r+1 <_r ⋯ <_r r-1` (zero-based).
Stage C3 of the PaperLib rebase: Mathlib's rotation `finCycle r` taken backwards, as PaperLib's
cyclic orders (`PaperLib.Fin.CyclicLt`) compare through it; `cycPos_eq_old_body` is the
earlier formula `((i : ℕ) + n - (r : ℕ)) % n`. -/
def cycPos (r i : Fin n) : ℕ := ((finCycle r).symm i).val

/-- PaperLib's private `PaperLib.Fin.val_finCycle_symm`
(`Combinatorics/Matroid/Positroid/DecoratedPerm.lean` line 54), proved again in lean_tp's
namespace, in the form of the earlier `cycPos`. -/
theorem val_finCycle_symm (r i : Fin n) :
    ((finCycle r).symm i).val = ((i : ℕ) + n - (r : ℕ)) % n := by
  have hr := r.isLt
  have hsymm : (finCycle r).symm i = i - r := rfl
  rw [hsymm, Fin.sub_def]
  simp only
  rw [show n - (r : ℕ) + i = (i : ℕ) + n - r by omega]

/-- The earlier body of `cycPos`. -/
theorem cycPos_eq_old_body (r i : Fin n) : cycPos r i = ((i : ℕ) + n - (r : ℕ)) % n :=
  val_finCycle_symm r i

/-! ### Grassmann necklaces (Definition 16.1) -/

/-- Definition 16.1: if `r ∈ I r` then `I (r+1) = (I r \ {r}) ∪ {j}` for some `j`;
if `r ∉ I r` then `I (r+1) = I r`. -/
def IsNecklace (I : Fin n → Finset (Fin n)) : Prop :=
  ∀ r : Fin n,
    (r ∈ I r → ∃ j : Fin n, I (finRotate n r) = insert j ((I r).erase r)) ∧
    (r ∉ I r → I (finRotate n r) = I r)

/-! ### Decorated permutations (Definition 13.3, Lemma 16.2) -/

/-- A decorated permutation. Fixed points in `white` are white (colour −1, coloops);
the other fixed points are black (colour 1, loops).
Stage C4a of the PaperLib rebase: PaperLib's `PaperLib.Matroid.DecoratedPerm`, whose colour `-1` marks a
white fixed point (coloop) and `1` a black one (loop). The old fields are the definitions `DecPerm.perm`
and `DecPerm.white` and the theorem `DecPerm.white_fixed`; `DecPerm.mk'` builds a value from them. -/
abbrev DecPerm (n : ℕ) := PaperLib.Matroid.DecoratedPerm n

/-- The old field `perm`: PaperLib's `toPerm`. -/
abbrev DecPerm.perm (π : DecPerm n) : Equiv.Perm (Fin n) := PaperLib.Matroid.DecoratedPerm.toPerm π

/-- The old field `white`: the fixed points of colour `-1` (coloops). -/
def DecPerm.white (π : DecPerm n) : Finset (Fin n) :=
  Finset.univ.filter fun i => PaperLib.Matroid.DecoratedPerm.col π i = -1

theorem DecPerm.mem_white {π : DecPerm n} {i : Fin n} :
    i ∈ π.white ↔ PaperLib.Matroid.DecoratedPerm.col π i = -1 := by
  unfold DecPerm.white
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The old field `white_fixed`. -/
theorem DecPerm.white_fixed (π : DecPerm n) : ∀ i ∈ π.white, π.perm i = i := by
  intro i hi
  by_contra hne
  have h0 := (PaperLib.Matroid.DecoratedPerm.col_eq_zero_iff π i).mpr hne
  rw [DecPerm.mem_white.mp hi] at h0
  exact absurd h0 (by decide)

/-- The colour, read off the old fields. -/
theorem DecPerm.col_eq (π : DecPerm n) (i : Fin n) :
    PaperLib.Matroid.DecoratedPerm.col π i =
      if π.perm i = i then (if i ∈ π.white then -1 else 1) else 0 := by
  rcases PaperLib.Matroid.DecoratedPerm.col_mem π i with h | h | h
  · have hf : π.perm i = i := by
      by_contra hne; have := (PaperLib.Matroid.DecoratedPerm.col_eq_zero_iff π i).mpr hne; omega
    have hw : i ∈ π.white := DecPerm.mem_white.mpr h
    simp [hf, hw, h]
  · have hf : π.perm i ≠ i := (PaperLib.Matroid.DecoratedPerm.col_eq_zero_iff π i).mp h
    simp [hf, h]
  · have hf : π.perm i = i := by
      by_contra hne; have := (PaperLib.Matroid.DecoratedPerm.col_eq_zero_iff π i).mpr hne; omega
    have hw : i ∉ π.white := fun hw => by have := DecPerm.mem_white.mp hw; omega
    simp [hf, hw, h]

/-- The smart constructor from the old fields: the same permutation, colour `-1` at the white fixed
points, `1` at the other fixed points. -/
def DecPerm.mk' (perm : Equiv.Perm (Fin n)) (white : Finset (Fin n))
    (_white_fixed : ∀ i ∈ white, perm i = i) : DecPerm n where
  toPerm := perm
  col i := if perm i = i then (if i ∈ white then -1 else 1) else 0
  col_mem i := by split_ifs <;> simp
  col_eq_zero_iff i := by split_ifs <;> simp_all

theorem DecPerm.mk'_perm (perm : Equiv.Perm (Fin n)) (white : Finset (Fin n))
    (h : ∀ i ∈ white, perm i = i) : (DecPerm.mk' perm white h).perm = perm := rfl

theorem DecPerm.mk'_white (perm : Equiv.Perm (Fin n)) (white : Finset (Fin n))
    (h : ∀ i ∈ white, perm i = i) : (DecPerm.mk' perm white h).white = white := by
  ext i
  rw [DecPerm.mem_white]
  show (if perm i = i then (if i ∈ white then -1 else 1) else 0 : ℤ) = -1 ↔ i ∈ white
  by_cases hw : i ∈ white
  · simp [h i hw, hw]
  · split_ifs <;> simp_all

/-- No black fixed point: every fixed point is white.
Stage C4a: PaperLib's form, no loop (`DecoratedPerm.IsLoop`); `LoopFree_iff_old_body` is the earlier body. -/
def DecPerm.LoopFree (π : DecPerm n) : Prop :=
  ∀ i, ¬ PaperLib.Matroid.DecoratedPerm.IsLoop π i

/-- The earlier body of `DecPerm.LoopFree`. -/
theorem DecPerm.LoopFree_iff_old_body (π : DecPerm n) :
    π.LoopFree ↔ ∀ i, π.perm i = i → i ∈ π.white := by
  unfold DecPerm.LoopFree
  refine forall_congr' fun i => ?_
  rw [PaperLib.Matroid.DecoratedPerm.isLoop_def, DecPerm.col_eq]
  by_cases hf : π.perm i = i <;> by_cases hw : i ∈ π.white <;> simp [hf, hw]

/-- Anti-exceedances in the usual order: `π⁻¹(i) > i`, or `i` a white fixed point. -/
def DecPerm.antiExc (π : DecPerm n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (i : ℕ) < (π.perm⁻¹ i : ℕ) ∨ i ∈ π.white

/-- Shifted anti-exceedance sets: `necklaceOf π r` is the source's `I_{r+1}(π)`,
the set of `i` with `i <_r π⁻¹(i)` or `i` a white fixed point.
Stage C4a: PaperLib's `DecoratedPerm.antiExceedance π r`; `necklaceOf_eq_old_body` is the earlier body. -/
def necklaceOf (π : DecPerm n) (r : Fin n) : Finset (Fin n) :=
  PaperLib.Matroid.DecoratedPerm.antiExceedance π r

/-- The earlier body of `necklaceOf`. -/
theorem necklaceOf_eq_old_body (π : DecPerm n) (r : Fin n) :
    necklaceOf π r = Finset.univ.filter fun i => cycPos r i < cycPos r (π.perm⁻¹ i) ∨ i ∈ π.white := by
  ext i
  rw [necklaceOf, PaperLib.Matroid.DecoratedPerm.mem_antiExceedance, Finset.mem_filter, DecPerm.mem_white]
  simp only [Finset.mem_univ, true_and]
  rfl

/-- Inverse map, permutation part: `π(r) = j` when `I (r+1) \ I r = {j}`, and `π(r) = r`
when `I (r+1) \ I r` is empty. -/
def necklacePerm (I : Fin n → Finset (Fin n)) (r : Fin n) : Fin n :=
  if h : (I (finRotate n r) \ I r).Nonempty then (I (finRotate n r) \ I r).min' h else r

/-- Inverse map, colour part: `r` is a white fixed point when `r ∈ I r` and
`I (r+1) = I r`. -/
def necklaceWhite (I : Fin n → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun r => r ∈ I r ∧ I (finRotate n r) = I r

/-! ### Lexicographic minima, matroid necklaces, Gale order (Lemma 16.3) -/

/-- `L` is lexicographically minimal in the family `F` for `<_r`: whenever a member `B`
has an element `x ∉ L`, some `y ∈ L \ B` comes before `x`. (Equivalently, the
`<_r`-first element of `L ∆ B` lies in `L`; on sets of equal size this is the
lexicographic order of the `<_r`-sorted sequences.) -/
def IsLexMin (F : Finset (Fin n) → Prop) (r : Fin n) (L : Finset (Fin n)) : Prop :=
  F L ∧ ∀ B, F B → ∀ x ∈ B, x ∉ L → ∃ y ∈ L, y ∉ B ∧ cycPos r y < cycPos r x

/-- The lexicographically minimal member of `F` for `<_r` (`∅` if there is none). -/
noncomputable def lexMin (F : Finset (Fin n) → Prop) (r : Fin n) : Finset (Fin n) :=
  open Classical in if h : ∃ L, IsLexMin F r L then h.choose else ∅

/-- The lexicographically minimal base of `M` for `<_r`.
Stage C4b of the PaperLib rebase: PaperLib's cyclic Gale-minimal base, which is the lexicographically minimal
base on every matroid; `lexMinBase_eq_old_body` (`TP/MatroidNecklace.lean`) is the earlier body. -/
noncomputable def lexMinBase (M : Matroid (Fin n)) (r : Fin n) : Finset (Fin n) :=
  PaperLib.Matroid.cyclicGaleMinBase M r

/-- Gale order for `<_r`: the two sets, sorted in `<_r`, compare componentwise.
Stage C3 of the PaperLib rebase: PaperLib's `PaperLib.Finset.CyclicGaleLe`; `GaleLE_eq_old_body`
is the earlier body, the comparison of the sorted `cycPos r` images. -/
def GaleLE (r : Fin n) (A B : Finset (Fin n)) : Prop :=
  PaperLib.Finset.CyclicGaleLe r A B

/-- Componentwise comparison of two sorted lists of naturals is PaperLib's (Mathlib-order) Gale
order `Finset.GaleLe`. -/
theorem forall₂_sort_iff_galeLe (X Y : Finset ℕ) :
    List.Forall₂ (· ≤ ·) (X.sort (· ≤ ·)) (Y.sort (· ≤ ·)) ↔ X.GaleLe Y := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨hlen, h⟩
    have hc : X.card = Y.card := by simpa using hlen
    refine (Finset.galeLe_iff_orderEmbOfFin rfl hc.symm).mpr fun i => ?_
    rw [Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]
    exact h i (by simp) (by simp [← hc])
  · intro h
    refine ⟨by simp [h.card_eq], fun i h1 h2 => ?_⟩
    have := (Finset.galeLe_iff_orderEmbOfFin rfl h.card_eq.symm).mp h ⟨i, by simpa using h1⟩
    rwa [Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply] at this

/-- The earlier body of `GaleLE`. -/
theorem GaleLE_eq_old_body (r : Fin n) (A B : Finset (Fin n)) :
    GaleLE r A B ↔
      List.Forall₂ (· ≤ ·) ((A.image (cycPos r)).sort (· ≤ ·)) ((B.image (cycPos r)).sort (· ≤ ·)) := by
  have him : ∀ S : Finset (Fin n),
      (S.map (finCycle r).symm.toEmbedding).image Fin.val = S.image (cycPos r) := by
    intro S; rw [Finset.map_eq_image, Finset.image_image]; rfl
  rw [forall₂_sort_iff_galeLe, ← him, ← him, Finset.galeLe_image_iff_of_strictMono Fin.val_strictMono,
    GaleLE, PaperLib.Finset.cyclicGaleLe_def]

/-! ### Cyclic symmetry (Remark 3.3) -/

/-- Twisted cyclic shift: new column `i` is old column `i+1`; new column `n-1` is
`(-1)^(k-1)` times old column `0`. -/
def twShift {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin n) R) :
    Matrix (Fin k) (Fin n) R :=
  Matrix.of fun a i => (if (i : ℕ) + 1 = n then (-1 : R) ^ (k - 1) else 1) * A a (finRotate n i)

/-- Rotation of a column set, `J ↦ J + 1`. -/
def rotateSet (J : Finset (Fin n)) : Finset (Fin n) := J.map (finRotate n).toEmbedding

/-- The necklace of a matrix: for each `r`, the lexicographically minimal column set
with nonzero maximal minor. -/
noncomputable def matrixNecklace {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin k) (Fin n) R) (r : Fin n) : Finset (Fin n) :=
  lexMin (fun J => maxMinor A J ≠ 0) r

/-! ### Bounded affine permutations (Galashin §2.1; stretch) -/

/-- A bounded affine permutation of period `n` (KLS): a bijection `f : ℤ → ℤ` with
`f(i+n) = f(i)+n` and `i ≤ f(i) ≤ i+n`.
Stage C4a of the PaperLib rebase: PaperLib's `PaperLib.BoundedAffinePerm`. The old fields are the
definition `BddAffPerm.f` and the theorems `bijective`, `periodic`, `self_le` and `le_add`;
`BddAffPerm.mk'` builds a value from them. -/
abbrev BddAffPerm (n : ℕ) := PaperLib.BoundedAffinePerm n

/-- The old field `f`: the function on `ℤ`. -/
abbrev BddAffPerm.f (g : BddAffPerm n) : ℤ → ℤ :=
  @DFunLike.coe (PaperLib.BoundedAffinePerm n) ℤ (fun _ => ℤ) _ g

/-- The old field `bijective`. -/
theorem BddAffPerm.bijective (g : BddAffPerm n) : Function.Bijective g.f :=
  (PaperLib.BoundedAffinePerm.toEquiv g).bijective

/-- The old field `periodic`. -/
theorem BddAffPerm.periodic (g : BddAffPerm n) : ∀ i, g.f (i + n) = g.f i + n :=
  PaperLib.BoundedAffinePerm.periodic g

/-- The old field `self_le`. -/
theorem BddAffPerm.self_le (g : BddAffPerm n) : ∀ i, i ≤ g.f i :=
  PaperLib.BoundedAffinePerm.lower_le g

/-- The old field `le_add`. -/
theorem BddAffPerm.le_add (g : BddAffPerm n) : ∀ i, g.f i ≤ i + n :=
  PaperLib.BoundedAffinePerm.le_upper g

/-- The smart constructor from the old fields. -/
noncomputable def BddAffPerm.mk' (f : ℤ → ℤ) (bijective : Function.Bijective f) (periodic : ∀ i, f (i + n) = f i + n)
    (self_le : ∀ i, i ≤ f i) (le_add : ∀ i, f i ≤ i + n) : BddAffPerm n :=
  ⟨Equiv.ofBijective f bijective, periodic, self_le, le_add⟩

theorem BddAffPerm.mk'_f (f : ℤ → ℤ) (bijective : Function.Bijective f)
    (periodic : ∀ i, f (i + n) = f i + n) (self_le : ∀ i, i ≤ f i) (le_add : ∀ i, f i ≤ i + n) :
    (BddAffPerm.mk' f bijective periodic self_le le_add).f = f := rfl

/-- The decorated permutation of a bounded affine permutation: `π(i) ≡ f(i) mod n`;
`f(i) = i + n` is a white fixed point, `f(i) = i` a black one. -/
def BddAffPerm.toFun (g : BddAffPerm n) (i : Fin n) : Fin n :=
  ⟨(g.f ((i : ℕ) : ℤ) % (n : ℤ)).toNat, by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have h1 : 0 ≤ g.f ((i : ℕ) : ℤ) % (n : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
    have h2 : g.f ((i : ℕ) : ℤ) % (n : ℤ) < n := Int.emod_lt_of_pos _ (by exact_mod_cast hn)
    omega⟩

/-- The affine lift of a decorated permutation on the window `[0, n)`:
`π(i)` if `π(i) > i`, `π(i) + n` if `π(i) < i`, `i + n` at a white and `i` at a black
fixed point. -/
def DecPerm.windowLift (π : DecPerm n) (i : Fin n) : ℤ :=
  if (i : ℕ) < (π.perm i : ℕ) then ((π.perm i : ℕ) : ℤ)
  else if (π.perm i : ℕ) < (i : ℕ) then ((π.perm i : ℕ) : ℤ) + n
  else if i ∈ π.white then ((i : ℕ) : ℤ) + n else ((i : ℕ) : ℤ)

end TP
