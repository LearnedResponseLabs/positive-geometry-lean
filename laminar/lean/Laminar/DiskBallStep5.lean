/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallStep4

/-! # Laminar, layer 6 (batch 3): one stacking step, the sides

The hull facets of the new stage, their edges of mixed colour, and the sides of the new polygon. -/

noncomputable section
namespace Laminar
variable {n : ℕ}

namespace StepHyp
variable {X : Config n 3} {c : Fin n → Bool} {Kf : Finset (Finset (Fin n))} {S F : Finset (Fin n)}
  {K₀ : Finset (Finset (Fin n))} {p u a b : Fin n} {τ : Finset (Fin n) → ℝ} {Φ : (Fin 3 → ℝ) → Pl}
  (H : StepHyp X c Kf S F K₀ p u a b τ Φ)
include H

lemma hbK : Balanced (insert (insert p F) K₀) c := fun T hT => H.hb T (H.hsub hT)

lemma hTK : TetStack (insert p S) (insert (insert p F) K₀) := TetStack.stack H.h H.hp H.hF H.hu

lemma bfK : boundaryFaces (insert (insert p F) K₀) =
    insert {p, u, a} (insert {p, a, b} (insert {p, u, b} (boundaryFaces K₀ \ {F}))) :=
  disk_boundary_stack H.h H.hp H.hF H.hu H.hFF H.roles.ua H.roles.ub H.roles.ab

/-- A hull facet of the new stage with two of its edges of mixed colour has no others. -/
lemma pair_in_face {F' : Finset (Fin n)} (hF' : F' ∈ boundaryFaces (insert (insert p F) K₀))
    {P Q : Finset (Fin n)} (hP : P ∈ mixedEdges (insert (insert p F) K₀) c)
    (hQ : Q ∈ mixedEdges (insert (insert p F) K₀) c) (hPF : P ⊆ F') (hQF : Q ⊆ F') (hPQ : P ≠ Q) :
    ∀ e ∈ mixedEdges (insert (insert p F) K₀) c, e ⊆ F' → e = P ∨ e = Q := by
  obtain ⟨A₀, B₀, -, hset⟩ := Set.ncard_eq_two.mp (boundaryFace_mixed_ncard_gen H.hTK H.hbK hF')
  have hP' : P ∈ {e | e ∈ mixedEdges (insert (insert p F) K₀) c ∧ e ⊆ F'} := ⟨hP, hPF⟩
  have hQ' : Q ∈ {e | e ∈ mixedEdges (insert (insert p F) K₀) c ∧ e ⊆ F'} := ⟨hQ, hQF⟩
  intro e he hef
  have := pair_members hset hP' hQ' hPQ e ⟨he, hef⟩
  exact this

lemma A_mem : ({u, a} : Finset (Fin n)) ∈ mixedEdges (insert (insert p F) K₀) c := by
  rw [H.hE]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ H.hAm)

lemma B_mem : ({u, b} : Finset (Fin n)) ∈ mixedEdges (insert (insert p F) K₀) c := by
  rw [H.hE]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ H.hBm)

lemma C_mem : ({p, a} : Finset (Fin n)) ∈ mixedEdges (insert (insert p F) K₀) c := by
  rw [H.hE]; exact Set.mem_insert _ _

lemma D_mem : ({p, b} : Finset (Fin n)) ∈ mixedEdges (insert (insert p F) K₀) c := by
  rw [H.hE]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

lemma F1_mem : ({p, u, a} : Finset (Fin n)) ∈ boundaryFaces (insert (insert p F) K₀) := by
  rw [H.bfK]; exact Set.mem_insert _ _

lemma F2_mem : ({p, a, b} : Finset (Fin n)) ∈ boundaryFaces (insert (insert p F) K₀) := by
  rw [H.bfK]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

lemma F3_mem : ({p, u, b} : Finset (Fin n)) ∈ boundaryFaces (insert (insert p F) K₀) := by
  rw [H.bfK]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

lemma ne_AC : ({u, a} : Finset (Fin n)) ≠ {p, a} := by
  simp [disk_pair_eq, H.roles.pu, H.roles.pu.symm, H.roles.pa, H.roles.pa.symm, H.roles.ua, H.roles.ua.symm]

lemma ne_AD : ({u, a} : Finset (Fin n)) ≠ {p, b} := by
  simp [disk_pair_eq, H.roles.pu, H.roles.pu.symm, H.roles.pb, H.roles.pb.symm, H.roles.ua, H.roles.ub,
    H.roles.ab, H.roles.ab.symm, H.roles.pa, H.roles.pa.symm]

lemma ne_DB : ({p, b} : Finset (Fin n)) ≠ {u, b} := by
  simp [disk_pair_eq, H.roles.pu, H.roles.pu.symm, H.roles.pb, H.roles.pb.symm, H.roles.ub, H.roles.ub.symm,
    H.roles.ab, H.roles.ab.symm]

lemma ne_CB : ({p, a} : Finset (Fin n)) ≠ {u, b} := by
  simp [disk_pair_eq, H.roles.pu, H.roles.pu.symm, H.roles.pa, H.roles.pa.symm, H.roles.ub, H.roles.ub.symm,
    H.roles.ab, H.roles.ab.symm, H.roles.ua, H.roles.ua.symm, H.roles.pb]

/-- The edges of mixed colour in the three new facets. -/
lemma pairs_F1 : ∀ e ∈ mixedEdges (insert (insert p F) K₀) c, e ⊆ ({p, u, a} : Finset (Fin n)) →
    e = {u, a} ∨ e = {p, a} :=
  H.pair_in_face H.F1_mem H.A_mem H.C_mem (by intro x hx; simp at hx ⊢; tauto)
    (by intro x hx; simp at hx ⊢; tauto) H.ne_AC

lemma pairs_F2 : ∀ e ∈ mixedEdges (insert (insert p F) K₀) c, e ⊆ ({p, a, b} : Finset (Fin n)) →
    e = {p, a} ∨ e = {p, b} :=
  H.pair_in_face H.F2_mem H.C_mem H.D_mem (by intro x hx; simp at hx ⊢; tauto)
    (by intro x hx; simp at hx ⊢; tauto) H.CD_ne

lemma pairs_F3 : ∀ e ∈ mixedEdges (insert (insert p F) K₀) c, e ⊆ ({p, u, b} : Finset (Fin n)) →
    e = {p, b} ∨ e = {u, b} :=
  H.pair_in_face H.F3_mem H.D_mem H.B_mem (by intro x hx; simp at hx ⊢; tauto)
    (by intro x hx; simp at hx ⊢; tauto) H.ne_DB

end StepHyp

end Laminar
