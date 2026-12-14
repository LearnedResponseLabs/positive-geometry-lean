/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BisectionFixtures
import Laminar.BisectionContact
import Laminar.BisectionBridge
import Laminar.CellFixtureProofs
noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma affine_nonzero_on_facet (X : Config n k) (F : Finset (Fin n))
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hg : ∀ a ∈ F, 0 ≤ g (X a))
    {a : Fin n} (ha : a ∈ F) (hp : 0 < g (X a)) :
    ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ (X '' (F : Set (Fin n)))), g y ≠ 0 := by
  intro y hy
  have haHull : X a ∈ convexHull ℝ (X '' (F : Set (Fin n))) :=
    subset_convexHull ℝ _ ⟨a, ha, rfl⟩
  apply ne_of_gt (affine_pos_on_intrinsicInterior g ?_ haHull hp hy)
  apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage g)
  rintro _ ⟨i, hi, rfl⟩
  exact hg i hi

lemma hulls_disjoint_of_sides (X : Config n k) (A B : Finset (Fin n))
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hA : ∀ a ∈ A, 0 ≤ g (X a))
    (hB : ∀ b ∈ B, g (X b) ≤ 0) {p : Fin k → ℝ} (hp : 0 < g p) :
    Disjoint (interior (convexHull ℝ (X '' (A : Set (Fin n)))))
      (interior (convexHull ℝ (X '' (B : Set (Fin n))))) := by
  have ha : ∀ y ∈ convexHull ℝ (X '' (A : Set (Fin n))), 0 ≤ g y := by
    apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage g)
    rintro _ ⟨i, hi, rfl⟩; exact hA i hi
  have hb : ∀ y ∈ convexHull ℝ (X '' (B : Set (Fin n))), g y ≤ 0 := by
    apply convexHull_min ?_ ((convex_Iic (0 : ℝ)).affine_preimage g)
    rintro _ ⟨i, hi, rfl⟩; exact hB i hi
  exact Set.disjoint_left.mpr (fun y hy hz => (not_lt_of_ge (hb y (interior_subset hz)))
    (affine_pos_on_interior g ha hp hy))
end Laminar
namespace Laminar.BisectionFixtures
open Laminar Laminar.Fixtures
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

def bipyramidQ : Fin 5 → Fin 3 → ℚ :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1/5, 1/5, -1]]

def octoQ : Fin 8 → Fin 3 → ℚ :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1/5, 1/5, 1/5], ![1/2, 2/3, 1/3], ![-1/2, 1/5, 1/3],
    ![1/3, -1/2, 1/5]]

lemma gp_of_rational3 {n : ℕ} (hn : 4 ≤ n) (X : Fin n → Fin 3 → ℚ)
    (h : ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      rationalOrient X ![a,b,c,d] ≠ 0) : GeneralPosition (fun i j => (X i j : ℝ)) := by
  apply (generalPosition_iff_orient_ne_zero hn _).mpr
  intro s hs
  rw [orient_cast]
  apply Rat.cast_ne_zero.mpr
  have he : s = ![s 0, s 1, s 2, s 3] := by ext i; fin_cases i <;> rfl
  rw [he]
  exact h _ _ _ _ (hs.ne (by decide)) (hs.ne (by decide)) (hs.ne (by decide))
    (hs.ne (by decide)) (hs.ne (by decide)) (hs.ne (by decide))

end Laminar.BisectionFixtures
