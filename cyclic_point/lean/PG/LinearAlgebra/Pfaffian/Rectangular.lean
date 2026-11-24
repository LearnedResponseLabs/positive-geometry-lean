/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.Pfaffian.Covariance
noncomputable section
open scoped BigOperators
open Finset
namespace PG.LinearAlgebra
variable {R : Type*} [CommRing R]

/-- Group the basis expansion of an alternating map by its increasing image.
The fiber construction follows the accepted TP.CauchyBinet proof. -/
lemma sum_alternating_minors {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (c : (Fin m → Fin n) → R)
    (hc : ∀ r, ¬ Function.Injective r → c r = 0)
    (hp : ∀ r (σ : Equiv.Perm (Fin m)), c (r ∘ σ) = (Equiv.Perm.sign σ : R) * c r) :
    (∑ r : Fin m → Fin n, (∏ i, A i (r i)) * c r) =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
        if hS : S.card = m then
          (A.submatrix id (fun i : Fin m => (S.orderIsoOfFin hS i : Fin n))).det *
            c (fun i : Fin m => (S.orderIsoOfFin hS i : Fin n))
        else 0 := by
  classical
  set F : (Fin m → Fin n) → R :=
    fun r => (∏ i : Fin m, A i (r i)) * c r with hF
  have hstep2 : ∀ r : Fin m → Fin n, ¬ Function.Injective r → F r = 0 := by
    intro r hr
    simp only [hF, hc r hr, mul_zero]
  have hstep3 : (∑ r : Fin m → Fin n, F r)
      = ∑ r ∈ (univ : Finset (Fin m → Fin n)).filter Function.Injective, F r := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : Function.Injective r
    · simp [hr]
    · simp [hr, hstep2 r hr]
  have hmaps : ∀ r ∈ (univ : Finset (Fin m → Fin n)).filter Function.Injective,
      Finset.image r univ ∈ (univ : Finset (Fin n)).powersetCard m := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hr.2, Finset.card_univ, Fintype.card_fin]
  have hstep4 : (∑ r ∈ (univ : Finset (Fin m → Fin n)).filter Function.Injective, F r)
      = ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
          ∑ r ∈ ((univ : Finset (Fin m → Fin n)).filter Function.Injective).filter
              (fun r => Finset.image r univ = S), F r := by
    rw [Finset.sum_fiberwise_of_maps_to hmaps F]
  have hstep5 : ∀ S ∈ (univ : Finset (Fin n)).powersetCard m,
      (∑ r ∈ ((univ : Finset (Fin m → Fin n)).filter Function.Injective).filter
              (fun r => Finset.image r univ = S), F r)
      = (if hS : S.card = m then
          (A.submatrix id (fun i : Fin m => (S.orderIsoOfFin hS i : Fin n))).det *
            c (fun i : Fin m => (S.orderIsoOfFin hS i : Fin n))
        else 0) := by
    intro S hS_mem
    have hS : S.card = m := (Finset.mem_powersetCard.mp hS_mem).2
    rw [dif_pos hS]
    set coeσ : Fin m → Fin n := fun i => (S.orderIsoOfFin hS i : Fin n) with hcoeσ
    have hcoeσ_inj : Function.Injective coeσ := by
      intro i j hij
      exact (S.orderIsoOfFin hS).injective (Subtype.ext hij)
    have hcoeσ_mem : ∀ i, coeσ i ∈ S := fun i => (S.orderIsoOfFin hS i).2
    have hcoeσ_image : Finset.image coeσ univ = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
        rw [← hi]; exact hcoeσ_mem i
      · rw [Finset.card_image_of_injective _ hcoeσ_inj, Finset.card_univ, Fintype.card_fin, hS]
    set As : Matrix (Fin m) (Fin m) R := A.submatrix id coeσ with hAs
    let cs : R := c coeσ
    set fiber : Finset (Fin m → Fin n) :=
      ((univ : Finset (Fin m → Fin n)).filter Function.Injective).filter
        (fun r => Finset.image r univ = S) with hfiber
    have hmemT : ∀ τ : Equiv.Perm (Fin m), coeσ ∘ τ ∈ fiber := by
      intro τ
      rw [hfiber, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, hcoeσ_inj.comp τ.injective⟩, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx
        rw [← hk]; exact hcoeσ_mem (τ k)
      · rw [Finset.card_image_of_injective _ (hcoeσ_inj.comp τ.injective), Finset.card_univ,
          Fintype.card_fin, hS]
    have hbuild : ∀ r ∈ fiber, ∃ τ : Equiv.Perm (Fin m), coeσ ∘ τ = r := by
      intro r hr
      rw [hfiber, Finset.mem_filter, Finset.mem_filter] at hr
      obtain ⟨⟨-, hrinj⟩, himg⟩ := hr
      have hforward : ∀ k : Fin m, ∃ l : Fin m, coeσ l = r k := by
        intro k
        have hmem : r k ∈ S := by
          rw [← himg]; exact Finset.mem_image_of_mem r (Finset.mem_univ k)
        rw [← hcoeσ_image] at hmem
        obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hmem
        exact ⟨l, hl⟩
      choose g hg using hforward
      have hg_inj : Function.Injective g := by
        intro a b hab
        apply hrinj
        rw [← hg a, ← hg b, hab]
      have hg_bij : Function.Bijective g := (Finite.injective_iff_bijective).mp hg_inj
      exact ⟨Equiv.ofBijective g hg_bij, funext hg⟩
    choose τ_of hτ_of using hbuild
    have huniq : ∀ (r : Fin m → Fin n) (hr : r ∈ fiber) (τ : Equiv.Perm (Fin m)),
        coeσ ∘ τ = r → τ = τ_of r hr := by
      intro r hr τ hτ
      apply Equiv.ext
      intro k
      apply hcoeσ_inj
      have h1 : coeσ (τ k) = r k := congrFun hτ k
      have h2 : coeσ (τ_of r hr k) = r k := congrFun (hτ_of r hr) k
      rw [h1, h2]
    have hbij : (∑ r ∈ fiber, F r) = ∑ τ : Equiv.Perm (Fin m), F (coeσ ∘ τ) := by
      apply Finset.sum_bij' (fun r hr => τ_of r hr) (fun τ _ => coeσ ∘ τ)
      case hi => intro r _; exact Finset.mem_univ _
      case hj => intro τ _; exact hmemT τ
      case left_neg => intro r hr; exact hτ_of r hr
      case right_neg => intro τ _; exact (huniq (coeσ ∘ τ) (hmemT τ) τ rfl).symm
      case h => intro r hr; rw [hτ_of r hr]
    rw [hbij]
    have hBdet (τ : Equiv.Perm (Fin m)) : c (coeσ ∘ τ) = (Equiv.Perm.sign τ : R) * cs :=
      hp coeσ τ
    have hAsum : As.det =
        ∑ τ : Equiv.Perm (Fin m), Equiv.Perm.sign τ * ∏ i : Fin m, A i ((coeσ ∘ τ) i) := by
      rw [← Matrix.det_transpose As, Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro τ _
      simp [As, Matrix.transpose_apply, Matrix.submatrix_apply, Function.comp_apply]
    calc (∑ τ : Equiv.Perm (Fin m), F (coeσ ∘ τ))
        = ∑ τ : Equiv.Perm (Fin m), (∏ i : Fin m, A i ((coeσ ∘ τ) i)) *
            (Equiv.Perm.sign τ * cs) := by
          apply Finset.sum_congr rfl
          intro τ _
          simp only [hF]
          rw [hBdet τ]
      _ = cs *
            ∑ τ : Equiv.Perm (Fin m), Equiv.Perm.sign τ * ∏ i : Fin m, A i ((coeσ ∘ τ) i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro τ _
          ring
      _ = cs * As.det := by rw [← hAsum]
      _ = As.det * cs := by ring
  rw [hstep3, hstep4]
  apply Finset.sum_congr rfl
  intro S hS_mem
  exact hstep5 S hS_mem

lemma alternating_eq_sum_minors {n k : ℕ}
    (F : (Fin n → R) [⋀^Fin k]→ₗ[R] R) (X : Matrix (Fin k) (Fin n) R) :
    F X = ∑ I : TP.Subset n k, (X.submatrix id (TP.index I)).det *
      F (fun i => Pi.single (TP.index I i) 1) := by
  classical
  have hx : X = (fun i => ∑ j : Fin n, X i j • Pi.single j (1 : R)) := by
    ext i j
    simp [Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  have he : F X = ∑ r : Fin k → Fin n, (∏ i, X i (r i)) *
      F (fun i => Pi.single (r i) 1) := by
    calc
      F X = F (fun i => ∑ j : Fin n, X i j • Pi.single j (1 : R)) := congrArg F hx
      _ = ∑ r : Fin k → Fin n, F (fun i => X i (r i) • Pi.single (r i) 1) :=
        MultilinearMap.map_sum _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        exact F.map_smul_univ _ _
  rw [he, sum_alternating_minors]
  · rw [Finset.sum_subtype (p := fun S : Finset (Fin n) => S.card = k) _ (by intro S; simp)]
    apply Finset.sum_congr rfl
    intro I _
    simp only [dif_pos I.property]
    rfl
  · intro r hr
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hr
    exact F.map_eq_zero_of_eq _ (congrArg (fun t => Pi.single t (1 : R)) hij) hne
  · intro r σ
    have h := F.map_perm (fun i => Pi.single (r i) 1) σ
    simpa [Function.comp_def, Units.smul_def, zsmul_eq_mul] using h

theorem pf_rect {n m : ℕ} (X : Matrix (Fin (2*m)) (Fin n) R)
    (A : Matrix (Fin n) (Fin n) R) (hA : IsAlt A) :
    pf (X * A * X.transpose) = ∑ I : TP.Subset n (2*m),
      (X.submatrix id (TP.index I)).det * pf (A.submatrix (TP.index I) (TP.index I)) := by
  obtain ⟨F, hF⟩ := pf_exists_form (m := m) A hA
  rw [← hF, alternating_eq_sum_minors]
  apply Finset.sum_congr rfl
  intro I _
  rw [pf_form_basis A F hF]

end PG.LinearAlgebra
