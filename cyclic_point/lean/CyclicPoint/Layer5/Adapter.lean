/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.Charts
noncomputable section
open scoped BigOperators
open Matrix
namespace CyclicPoint.Layer5
variable {n q k : ℕ}

lemma strictMono_of_block (D : OrderedBlocks n q) (f : Fin k → Fin n)
    (h : StrictMono (D.block ∘ f)) : StrictMono f := by
  intro a b hab
  by_contra hn
  exact (not_le_of_gt (h hab)) (D.monotone (le_of_not_gt hn))

lemma tuple_positive (D : OrderedBlocks n q) (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : CollisionCell D X) (f : Fin k → Fin n) (hf : StrictMono (D.block ∘ f)) :
    0 < (X.submatrix id f).det := by
  have hm := strictMono_of_block D f hf
  have hs : Separated D (imageBasis f hm.injective) := by
    intro a b hab
    rw [index_imageBasis f hm] at hab
    exact hf.injective hab
  have hh := (hX _).1 hs
  simpa only [plucker, index_imageBasis f hm] using hh

lemma tuple_zero (D : OrderedBlocks n q) (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : CollisionCell D X) (f : Fin k → Fin n) (hf : ¬ Function.Injective (D.block ∘ f)) :
    (X.submatrix id f).det = 0 := by
  classical
  by_cases hi : Function.Injective f
  · let I := imageBasis f hi
    have forward : ∀ a, ∃ b, TP.index I b = f a := by
      intro a
      have ha : f a ∈ I.1 := Finset.mem_image_of_mem _ (Finset.mem_univ a)
      rw [← image_index I] at ha
      obtain ⟨b,_,hb⟩ := Finset.mem_image.mp ha
      exact ⟨b,hb⟩
    choose g hg using forward
    have hg_inj : Function.Injective g := by
      intro a b hab
      apply hi
      rw [← hg a, ← hg b, hab]
    let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have he : TP.index I ∘ e = f := funext hg
    have hn : ¬ Separated D I := by
      intro hs
      apply hf
      intro a b hab
      apply e.injective
      apply hs
      change D.block (TP.index I (g a)) = D.block (TP.index I (g b))
      simpa only [Function.comp_apply, hg] using hab
    have hz := (hX I).2 hn
    have hm : X.submatrix id f = (X.submatrix id (TP.index I)).submatrix id e := by
      rw [← he]
      rfl
    rw [hm, Matrix.det_permute', show (X.submatrix id (TP.index I)).det = 0 from hz, mul_zero]
  · obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hi
    apply Matrix.det_zero_of_column_eq hne
    intro i
    simp [hab]

lemma basis_containing (hk : 1 ≤ k) (hkq : k ≤ q) (a : Fin q) :
    ∃ J : Bases q k, a ∈ J.1 := by
  classical
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin q)).erase a) (n := k-1) (by simp; omega)
  have ha : a ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
  refine ⟨⟨insert a S, ?_⟩, Finset.mem_insert_self _ _⟩
  rw [Finset.card_insert_of_notMem ha, hcard]
  omega

lemma cell_collinear (D : OrderedBlocks n q) (hk : 1 ≤ k) (hkq : k ≤ q)
    (X : Matrix (Fin k) (Fin n) ℝ) (hX : CollisionCell D X)
    (i j : Fin n) (hij : D.block i = D.block j) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, X t j = c * X t i := by
  classical
  obtain ⟨J,hJ⟩ := basis_containing hk hkq (D.block i)
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp ((image_index J).symm ▸ hJ)
  choose rep hrep using D.onto
  let f : Fin k → Fin n := Function.update (rep ∘ TP.index J) a i
  have hbf : D.block ∘ f = TP.index J := by
    funext b
    by_cases hb : b = a
    · subst b; simpa [f] using ha.symm
    · simp [f, hb, hrep]
  have hmono : StrictMono (D.block ∘ f) := hbf.symm ▸ index_strictMono J
  let A := X.submatrix id f
  have hA : 0 < A.det := tuple_positive D X hX f hmono
  let v : Fin k → ℝ := A⁻¹.mulVec (fun t => X t j)
  have hsolve : A.mulVec v = (fun t => X t j) := by
    change A.mulVec (A⁻¹.mulVec (fun t => X t j)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.ne'), Matrix.one_mulVec]
  have hcr (b : Fin k) : A.det * v b = (X.submatrix id (Function.update f b j)).det := by
    simpa only [A, v, Matrix.mul_apply, Matrix.mulVec, dotProduct] using chart_entry X f hA.ne' b j
  have hv : ∀ b, b ≠ a → v b = 0 := by
    intro b hba
    have hz : (X.submatrix id (Function.update f b j)).det = 0 := by
      apply tuple_zero D X hX
      intro hinj
      apply hba
      apply hinj
      have hfa : f a = i := by simp [f]
      simp [Function.comp_apply, hba.symm, hfa, hij]
    exact (mul_eq_zero.mp ((hcr b).trans hz)).resolve_left hA.ne'
  have hpos : 0 < v a := by
    have hm : D.block ∘ Function.update f a j = TP.index J := by
      funext b
      by_cases hb : b = a
      · subst b; simp [← hij, ha]
      · simpa [hb] using congrFun hbf b
    have hp := tuple_positive D X hX (Function.update f a j) (hm.symm ▸ index_strictMono J)
    rw [← hcr a] at hp
    exact pos_of_mul_pos_right hp hA.le
  refine ⟨v a,hpos,fun t => ?_⟩
  have hh := congrFun hsolve t
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a] at hh
  · simpa [A, f, mul_comm] using hh.symm
  · intro b _ hba; rw [hv b hba, mul_zero]
  · simp

theorem collisionCell_iff (D : OrderedBlocks n q) (hk : 1 ≤ k) (hkq : k ≤ q) (X : Matrix (Fin k) (Fin n) ℝ) :
    CollisionCell D X ↔ ∃ Y w, PositiveMaximal Y ∧ (∀ j, 0 < w j) ∧ X = collisionMatrix D Y w := by
  constructor
  · intro hX
    choose rep hrep using D.onto
    have hc (j : Fin n) := cell_collinear D hk hkq X hX (rep (D.block j)) j (hrep _)
    choose w hw he using hc
    let Y : Matrix (Fin k) (Fin q) ℝ := X.submatrix id rep
    refine ⟨Y,w,?_,hw,?_⟩
    · intro J
      change 0 < (X.submatrix id (rep ∘ TP.index J)).det
      apply tuple_positive D X hX
      simpa only [Function.comp_def, hrep] using index_strictMono J
    · ext i j
      exact he j i
  · rintro ⟨Y,w,hY,hw,rfl⟩
    exact collisionMatrix_cell D Y hY w hw
lemma cell_fullRank (D : OrderedBlocks n q) (hkq : k ≤ q) (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : CollisionCell D X) : FullRowRank X := by
  letI := Layer2.bases_nonempty hkq
  let J : Bases q k := Classical.arbitrary _
  choose rep hrep using D.onto
  apply fullRank_of_minor X (rep ∘ TP.index J)
  apply ne_of_gt
  apply tuple_positive D X hX
  simpa only [Function.comp_def, hrep] using index_strictMono J

end CyclicPoint.Layer5
