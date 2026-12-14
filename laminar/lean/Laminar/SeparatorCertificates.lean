/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SeparatorAdmissible
noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma vertex_of_strict_form (X : Config n k) (S : Finset (Fin n)) (a : Fin n)
    (f : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hf : ∀ b ∈ S, b ≠ a → f (X a) < f (X b)) :
    X a ∉ convexHull ℝ (X '' (↑(S.erase a) : Set (Fin n))) := by
  have h : convexHull ℝ (X '' (↑(S.erase a) : Set (Fin n))) ⊆ {y | f (X a) < f y} := by
    apply convexHull_min ?_ ((convex_Ioi (f (X a))).affine_preimage f)
    rintro _ ⟨b, hb, rfl⟩
    exact hf b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1
  exact fun ha => (lt_irrefl (f (X a))) (h ha)

lemma hull_nonneg_form (X : Config n k) (S : Finset (Fin n))
    (f : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hf : ∀ a ∈ S, 0 ≤ f (X a)) :
    ∀ y ∈ convexHull ℝ (X '' (S : Set (Fin n))), 0 ≤ f y := by
  apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage f)
  rintro _ ⟨a, ha, rfl⟩
  exact hf a ha

lemma triple_mem_hull (X : Config n k) (S : Finset (Fin n)) (a b c : Fin n)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (u v w : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1) :
    u • X a + v • X b + w • X c ∈ convexHull ℝ (X '' (S : Set (Fin n))) := by
  apply mem_convexHull_of_exists_fintype ![u,v,w] ![X a,X b,X c]
  · intro i; fin_cases i <;> assumption
  · simpa [Fin.sum_univ_succ, add_assoc] using hs
  · intro i; fin_cases i
    · exact ⟨a, ha, rfl⟩
    · exact ⟨b, hb, rfl⟩
    · exact ⟨c, hc, rfl⟩
  · simp [Fin.sum_univ_succ, add_assoc]
end Laminar
