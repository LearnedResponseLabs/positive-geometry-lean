/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistRowSigns
import Laminar.ColourBoundary

noncomputable section
open Classical
open scoped Matrix
namespace Laminar
variable {n : ℕ}
set_option maxHeartbeats 1000000

def coexistQuadLabels (q : Fin 4 → Fin n) : Finset (Fin n) := Finset.univ.image q

@[simp] lemma mem_coexistQuadLabels {q : Fin 4 → Fin n} {a : Fin n} :
    a ∈ coexistQuadLabels q ↔ ∃ i, q i = a := by simp [coexistQuadLabels]

lemma coexistQuadLabels_card {q : Fin 4 → Fin n} (hq : Function.Injective q) :
    (coexistQuadLabels q).card = 4 := by
  rw [coexistQuadLabels, Finset.card_image_of_injective _ hq]
  simp

lemma coexist_orient_ne (X : Config n 3) (hX : GeneralPosition X)
    (q : Fin 4 → Fin n) (hq : Function.Injective q) : orient X q ≠ 0 := by
  have hn : 4 ≤ n := by simpa using Fintype.card_le_of_injective q hq
  exact (generalPosition_iff_orient_ne_zero hn X).mp hX q hq

lemma coexist_reorder {q r : Fin 4 → Fin n} (hq : Function.Injective q)
    (hr : Function.Injective r) (he : coexistQuadLabels q = coexistQuadLabels r) :
    ∃ σ : Equiv.Perm (Fin 4), r = q ∘ σ := by
  have hex (i : Fin 4) : ∃ j, q j = r i := by
    apply mem_coexistQuadLabels.mp
    rw [he]
    exact mem_coexistQuadLabels.mpr ⟨i, rfl⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    apply hr
    rw [← hf i, ← hf j, hij]
  exact ⟨Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩,
    funext (fun i => (hf i).symm)⟩

lemma coexist_sign_reorder (X Y : Config n 3) {q r : Fin 4 → Fin n}
    (hq : Function.Injective q) (hr : Function.Injective r)
    (he : coexistQuadLabels q = coexistQuadLabels r)
    (hs : SignType.sign (orient Y q) = SignType.sign (orient X q)) :
    SignType.sign (orient Y r) = SignType.sign (orient X r) := by
  obtain ⟨σ, rfl⟩ := coexist_reorder hq hr he
  rw [coexist_orient_perm, coexist_orient_perm]
  rcases forms_perm_sign_cases σ with hh | hh
  · simpa [hh] using hs
  · simpa [hh, Left.sign_neg] using congrArg Neg.neg hs

/-- The orientation constraints of a fill on a subset of the labels, closed
under reordering of each quadruple. -/
def CoexistRequired (S : Finset (Fin n)) (K : Finset (Finset (Fin n))) (q : Fin 4 → Fin n) : Prop :=
  Function.Injective q ∧ coexistQuadLabels q ⊆ S ∧
    (coexistQuadLabels q ∈ K ∨ ∃ F ∈ colourBoundary K, F ⊆ coexistQuadLabels q)

def CoexistPartial (S : Finset (Fin n)) (K : Finset (Finset (Fin n))) (X Y : Config n 3) : Prop :=
  ∀ q, CoexistRequired S K q → SignType.sign (orient Y q) = SignType.sign (orient X q)

lemma CoexistPartial.refl (S : Finset (Fin n)) (K : Finset (Finset (Fin n))) (X : Config n 3) :
    CoexistPartial S K X X := fun _ _ => rfl

lemma CoexistPartial.trans {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} {X Y Z : Config n 3}
    (hXY : CoexistPartial S K X Y) (hYZ : CoexistPartial S K Y Z) : CoexistPartial S K X Z :=
  fun q hq => (hYZ q hq).trans (hXY q hq)

lemma coexistPartial_update_convex (S : Finset (Fin n)) (K : Finset (Finset (Fin n)))
    (X B : Config n 3) (p : Fin n) :
    Convex ℝ {z | CoexistPartial S K X (Function.update B p z)} := by
  intro x hx y hy a b ha hb hab q hq
  have he : 1-b = a := by linarith
  have h := coexist_sign_mix hb (show b ≤ 1 by linarith)
    ((hx q hq).trans (hy q hq).symm)
  rw [← coexist_orient_update_affine, he] at h
  exact h.trans (hx q hq)

lemma coexistPartial_univ_fill {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K)
    {X Y : Config n 3} (h : CoexistPartial Finset.univ K X Y) : FillPersists K X Y := by
  have hlabels (a b c d : Fin n) : coexistQuadLabels ![a,b,c,d] = {a,b,c,d} := by
    ext r
    simp [coexistQuadLabels, Fin.exists_fin_succ]
    tauto
  have hinj (a b c d : Fin n) (hc : ({a,b,c,d} : Finset (Fin n)).card = 4) :
      Function.Injective (![a,b,c,d] : Fin 4 → Fin n) := by
    have hh : Set.InjOn (![a,b,c,d] : Fin 4 → Fin n) (↑(Finset.univ : Finset (Fin 4))) := by
      apply Finset.injOn_of_card_image_eq
      rw [← coexistQuadLabels, hlabels, hc]
      simp
    exact fun i j hij => hh (Finset.mem_univ i) (Finset.mem_univ j) hij
  constructor
  · intro a b c d ht
    exact h _ ⟨hinj a b c d (hK.tile_card _ ht), Finset.subset_univ _,
      Or.inl (by rwa [hlabels])⟩
  · intro a b c d hF hu hd
    have hc : ({a,b,c,d} : Finset (Fin n)).card = 4 := by
      have he : ({a,b,c,d} : Finset (Fin n)) = insert d {a,b,c} := by ext i; simp; tauto
      rw [he, Finset.card_insert_of_notMem hd, hF]
    exact h _ ⟨hinj a b c d hc, Finset.subset_univ _, Or.inr
      ⟨{a,b,c}, mem_colourBoundary.mpr ⟨hF, hu⟩, by rw [hlabels]; intro i hi; simp_all; tauto⟩⟩

end Laminar
