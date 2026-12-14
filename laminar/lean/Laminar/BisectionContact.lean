/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BisectionAffine
noncomputable section
namespace Laminar
variable {n k : ℕ}

theorem hull_inter_eq_of_disjoint_interiors (X : Config n k) (hgp : GeneralPosition X) (A B : Finset (Fin n))
    (hA : k + 1 ≤ A.card) (hB : k + 1 ≤ B.card)
    (hd : Disjoint (interior (convexHull ℝ (X '' (A : Set (Fin n)))))
      (interior (convexHull ℝ (X '' (B : Set (Fin n)))))) :
    convexHull ℝ (X '' (A : Set (Fin n))) ∩ convexHull ℝ (X '' (B : Set (Fin n))) =
      convexHull ℝ (X '' ((A ∩ B : Finset (Fin n)) : Set (Fin n))) := by
  classical
  let H (S : Finset (Fin n)) := convexHull ℝ (X '' (S : Set (Fin n)))
  have hIA := gp_hull_interior X hgp A hA
  have hIB := gp_hull_interior X hgp B hB
  obtain ⟨f, u, hfA, hfB⟩ := geometric_hahn_banach_open_open
    (convex_convexHull ℝ _).interior isOpen_interior
    (convex_convexHull ℝ _).interior isOpen_interior hd
  have hle : ∀ x ∈ H A, f x ≤ u := by
    intro x hx
    apply closure_minimal (fun x hx => (hfA x hx).le) (isClosed_Iic.preimage f.continuous)
    simpa [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hIA]
      using subset_closure hx
  have hge : ∀ x ∈ H B, u ≤ f x := by
    intro x hx
    apply closure_minimal (fun x hx => (hfB x hx).le) (isClosed_Ici.preimage f.continuous)
    simpa [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hIB]
      using subset_closure hx
  let g : (Fin k → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ u - f.toLinearMap.toAffineMap
  have hg (x) : g x = u - f x := rfl
  have hgn : g ≠ 0 := by
    obtain ⟨x, hx⟩ := hIA
    intro he
    have he' : g x = 0 := congrArg (fun q : (Fin k → ℝ) →ᵃ[ℝ] ℝ => q x) he
    have := hfA x hx
    rw [hg] at he'
    linarith
  let Z := Finset.univ.filter fun a => g (X a) = 0
  let A0 := A.filter fun a => g (X a) = 0
  let B0 := B.filter fun a => g (X a) = 0
  have hAZ : A0 ⊆ Z := fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  have hBZ : B0 ⊆ Z := fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  have hi := hgp Z (Nat.le_succ_of_le (gp_zero_card X hgp g hgn))
  have hpoints : AffineIndependent ℝ ((↑) : (Z.image X) → (Fin k → ℝ)) := by
    have he : (↑(Z.image X) : Set (Fin k → ℝ)) = Set.range (fun i : Z => X i) := by
      ext x
      simp
    change AffineIndependent ℝ ((↑) : (↑(Z.image X) : Set (Fin k → ℝ)) → (Fin k → ℝ))
    rw [he]
    exact hi.range
  have hcut := hpoints.convexHull_inter (Finset.image_subset_image hAZ) (Finset.image_subset_image hBZ)
  apply Set.Subset.antisymm
  · rintro y ⟨hyA, hyB⟩
    have hy0 : g y = 0 := by rw [hg]; exact sub_eq_zero.mpr (le_antisymm (hge y hyB) (hle y hyA))
    have hyA0 : y ∈ H A0 := hull_zero_cut X A g
      (fun a ha => by rw [hg]; exact sub_nonneg.mpr (hle _ (subset_convexHull ℝ _ ⟨a, ha, rfl⟩))) hyA hy0
    have hyB0 : y ∈ H B0 := by
      have hh := hull_zero_cut X B (-g)
        (fun a ha => show 0 ≤ -g (X a) by rw [hg]; linarith [hge _ (subset_convexHull ℝ _ ⟨a, ha, rfl⟩)])
        hyB (show (-g) y = 0 by change -g y = 0; rw [hy0, neg_zero])
      simpa [H, B0] using hh
    have hh : y ∈ convexHull ℝ (↑(A0.image X) ∩ ↑(B0.image X) : Set (Fin k → ℝ)) := by
      rw [hcut]
      simpa only [H, Finset.coe_image, Set.mem_inter_iff] using And.intro hyA0 hyB0
    apply convexHull_mono ?_ hh
    rintro z ⟨hzA, hzB⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzA
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hzB
    have hab : a = b := congrArg Subtype.val (hi.injective (show X (⟨a, hAZ ha⟩ : Z) = X (⟨b, hBZ hb⟩ : Z) from he.symm))
    exact ⟨a, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).1, hab ▸ (Finset.mem_filter.mp hb).1⟩, rfl⟩
  · exact Set.subset_inter
      (convexHull_mono (Set.image_mono (show (↑(A ∩ B) : Set (Fin n)) ⊆ ↑A from fun _ h => (Finset.mem_inter.mp h).1)))
      (convexHull_mono (Set.image_mono (show (↑(A ∩ B) : Set (Fin n)) ⊆ ↑B from fun _ h => (Finset.mem_inter.mp h).2)))
end Laminar
