/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallStep5

/-! # Laminar, layer 6 (batch 3): one stacking step, the sides of the new polygon -/

noncomputable section
namespace Laminar
variable {n : ℕ}

namespace StepHyp
variable {X : Config n 3} {c : Fin n → Bool} {Kf : Finset (Finset (Fin n))} {S F : Finset (Fin n)}
  {K₀ : Finset (Finset (Fin n))} {p u a b : Fin n} {τ : Finset (Fin n) → ℝ} {Φ : (Fin 3 → ℝ) → Pl}
  (H : StepHyp X c Kf S F K₀ p u a b τ Φ)
include H

lemma old_edge_of_sub {F' e : Finset (Fin n)} (hF' : F' ∈ boundaryFaces K₀)
    (he : e ∈ mixedEdges (insert (insert p F) K₀) c) (hef : e ⊆ F') : e ∈ mixedEdges K₀ c := by
  rw [H.hE] at he
  rcases he with rfl | rfl | he
  · exfalso
    obtain ⟨-, T, ⟨hT, hFT⟩, -⟩ := hF'
    exact H.old_no_p hT (hFT (hef (by simp)))
  · exfalso
    obtain ⟨-, T, ⟨hT, hFT⟩, -⟩ := hF'
    exact H.old_no_p hT (hFT (hef (by simp)))
  · exact he

lemma old_pair_ne {F' e e' : Finset (Fin n)} (hold : F' ∈ boundaryFaces K₀) (hneF : F' ≠ F)
    (he : e ∈ mixedEdges K₀ c) (he' : e' ∈ mixedEdges K₀ c) (hef : e ⊆ F') (hef' : e' ⊆ F') :
    ¬ (τ e = τ {u, a} ∧ τ e' = τ {u, b}) := by
  rintro ⟨h1, h2⟩
  have e1 : e = {u, a} := H.inv.tau_inj he H.hAm h1
  have e2 : e' = {u, b} := H.inv.tau_inj he' H.hBm h2
  subst e1 e2
  have hsub : F ⊆ F' := by
    rw [H.hFF]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hef (by simp)
    · exact hef (by simp)
    · exact hef' (by simp)
  exact hneF (Finset.eq_of_subset_of_card_le hsub (by rw [hold.1, H.hF])).symm

section Hti
variable {qC qD : ℝ} (hti : TwoInsert (τ '' mixedEdges K₀ c) (τ {u, a}) (τ {u, b}) qC qD)
include hti

lemma decode_C {e : Finset (Fin n)} (he : e ∈ mixedEdges (insert (insert p F) K₀) c)
    (h : tauNew p a b τ qC qD e = qC) : e = {p, a} := by
  rw [H.hE] at he
  rcases he with rfl | rfl | he
  · rfl
  · rw [H.tauNew_D hti] at h; exact absurd h.symm hti.ne_CD
  · rw [H.tauNew_old hti he] at h; exact absurd (h ▸ Set.mem_image_of_mem τ he) hti.fresh_C

lemma decode_D {e : Finset (Fin n)} (he : e ∈ mixedEdges (insert (insert p F) K₀) c)
    (h : tauNew p a b τ qC qD e = qD) : e = {p, b} := by
  rw [H.hE] at he
  rcases he with rfl | rfl | he
  · rw [H.tauNew_C hti] at h; exact absurd h hti.ne_CD
  · rfl
  · rw [H.tauNew_old hti he] at h
    exact absurd (h ▸ Set.mem_insert_of_mem qC (Set.mem_image_of_mem τ he)) hti.fresh_D

lemma decode_old {e : Finset (Fin n)} (he : e ∈ mixedEdges (insert (insert p F) K₀) c)
    (h : tauNew p a b τ qC qD e ∈ τ '' mixedEdges K₀ c) : e ∈ mixedEdges K₀ c := by
  rw [H.hE] at he
  rcases he with rfl | rfl | he
  · rw [H.tauNew_C hti] at h; exact absurd h hti.fresh_C
  · rw [H.tauNew_D hti] at h; exact absurd (Set.mem_insert_of_mem qC h) hti.fresh_D
  · exact he

lemma side1_new : ∀ F' ∈ boundaryFaces (insert (insert p F) K₀), ∀ e ∈ mixedEdges (insert (insert p F) K₀) c,
    ∀ e' ∈ mixedEdges (insert (insert p F) K₀) c, e ⊆ F' → e' ⊆ F' → e ≠ e' →
    IsSide (tauNew p a b τ qC qD '' mixedEdges (insert (insert p F) K₀) c) (tauNew p a b τ qC qD e)
      (tauNew p a b τ qC qD e') ∨
    IsSide (tauNew p a b τ qC qD '' mixedEdges (insert (insert p F) K₀) c) (tauNew p a b τ qC qD e')
      (tauNew p a b τ qC qD e) := by
  intro F' hF' e he e' he' hef hef' hne
  rw [H.tauNew_image hti]
  have hA := H.tauNew_old hti H.hAm
  have hB := H.tauNew_old hti H.hBm
  have hC := H.tauNew_C hti
  have hD := H.tauNew_D hti
  have hF0 := hF'
  rw [H.bfK] at hF'
  rcases hF' with rfl | rfl | rfl | ⟨hold, hneF⟩
  · rcases H.pairs_F1 e he hef with rfl | rfl <;> rcases H.pairs_F1 e' he' hef' with rfl | rfl
    · exact absurd rfl hne
    · left; rw [hA, hC]; exact hti.sideAC
    · right; rw [hA, hC]; exact hti.sideAC
    · exact absurd rfl hne
  · rcases H.pairs_F2 e he hef with rfl | rfl <;> rcases H.pairs_F2 e' he' hef' with rfl | rfl
    · exact absurd rfl hne
    · left; rw [hC, hD]; exact hti.sideCD
    · right; rw [hC, hD]; exact hti.sideCD
    · exact absurd rfl hne
  · rcases H.pairs_F3 e he hef with rfl | rfl <;> rcases H.pairs_F3 e' he' hef' with rfl | rfl
    · exact absurd rfl hne
    · left; rw [hD, hB]; exact hti.sideDB
    · right; rw [hD, hB]; exact hti.sideDB
    · exact absurd rfl hne
  · have hneF' : F' ≠ F := hneF
    have heE := H.old_edge_of_sub hold he hef
    have he'E := H.old_edge_of_sub hold he' hef'
    rw [H.tauNew_old hti heE, H.tauNew_old hti he'E]
    rcases H.inv.side1 F' hold e heE e' he'E hef hef' hne with h1 | h1
    · exact Or.inl (hti.old h1 (H.old_pair_ne hold hneF' heE he'E hef hef'))
    · exact Or.inr (hti.old h1 (H.old_pair_ne hold hneF' he'E heE hef' hef))

lemma decode_A {e : Finset (Fin n)} (he : e ∈ mixedEdges (insert (insert p F) K₀) c)
    (h : tauNew p a b τ qC qD e = τ {u, a}) : e = {u, a} := by
  have heE := H.decode_old hti he (h ▸ Set.mem_image_of_mem τ H.hAm)
  rw [H.tauNew_old hti heE] at h
  exact H.inv.tau_inj heE H.hAm h

lemma decode_B {e : Finset (Fin n)} (he : e ∈ mixedEdges (insert (insert p F) K₀) c)
    (h : tauNew p a b τ qC qD e = τ {u, b}) : e = {u, b} := by
  have heE := H.decode_old hti he (h ▸ Set.mem_image_of_mem τ H.hBm)
  rw [H.tauNew_old hti heE] at h
  exact H.inv.tau_inj heE H.hBm h

lemma side2_new : ∀ e ∈ mixedEdges (insert (insert p F) K₀) c, ∀ e' ∈ mixedEdges (insert (insert p F) K₀) c,
    IsSide (tauNew p a b τ qC qD '' mixedEdges (insert (insert p F) K₀) c) (tauNew p a b τ qC qD e)
      (tauNew p a b τ qC qD e') → e ∪ e' ∈ boundaryFaces (insert (insert p F) K₀) := by
  intro e he e' he' hs
  rw [H.tauNew_image hti] at hs
  rcases hti.cases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hold, hneAB⟩
  · rw [H.decode_A hti he h1, H.decode_C hti he' h2, union_aux1]; exact H.F1_mem
  · rw [H.decode_C hti he h1, H.decode_D hti he' h2, union_aux2]; exact H.F2_mem
  · rw [H.decode_D hti he h1, H.decode_B hti he' h2, union_aux3]; exact H.F3_mem
  · have heE := H.decode_old hti he hold.1
    have he'E := H.decode_old hti he' hold.2.1
    rw [H.tauNew_old hti heE, H.tauNew_old hti he'E] at hold hneAB
    have hbf := H.inv.side2 e heE e' he'E hold
    have hneF : e ∪ e' ≠ F := by
      intro hF'
      have hsub1 : e ⊆ F := hF' ▸ Finset.subset_union_left
      have hsub2 : e' ⊆ F := hF' ▸ Finset.subset_union_right
      have hne : τ e ≠ τ e' := hold.2.2.1
      rcases H.hall e heE hsub1 with rfl | rfl <;> rcases H.hall e' he'E hsub2 with rfl | rfl
      · exact absurd rfl hne
      · exact hneAB ⟨rfl, rfl⟩
      · obtain ⟨x, hx, hxA, hxB⟩ := hti.third
        have f1 := H.hside.2.2.2 x hx hxA hxB
        have f2 := hold.2.2.2 x hx hxB hxA
        linarith [omg_swap_left (τ {u, a}) (τ {u, b}) x]
      · exact absurd rfl hne
    rw [H.bfK]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hbf, hneF⟩))

end Hti

lemma lerp_mem_face {F' e e' : Finset (Fin n)} (he : e ∈ mixedEdges K₀ c) (he' : e' ∈ mixedEdges K₀ c)
    (hef : e ⊆ F') (hef' : e' ⊆ F') {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) • emidE X e + θ • emidE X e' ∈ tileLevel X F' c := by
  have hmem : ∀ {e : Finset (Fin n)}, e ∈ mixedEdges K₀ c → e ⊆ F' → emidE X e ∈ tileLevel X F' c := by
    intro e he hef
    obtain ⟨x, y, rfl, hx, hy, -, -, hxT, hyT⟩ := disk_mixed_pair_exists he
    have hxy : x ≠ y := by rintro rfl; rw [hx] at hy; exact absurd hy (by simp)
    rw [emidE_pair X hxy, emid_eq_midpoint, diskLevel_hull]
    exact subset_convexHull ℝ _ ⟨x, hef (by simp), y, hef (by simp), hx, hy, rfl⟩
  have hconv : Convex ℝ (tileLevel X F' c) := diskLevel_convex X F' c
  exact hconv (hmem he hef) (hmem he' hef') (sub_nonneg.mpr h1) h0 (by ring)

lemma third_elem : ∃ x ∈ τ '' mixedEdges K₀ c, x ≠ τ {u, a} ∧ x ≠ τ {u, b} := by
  obtain ⟨e₁, h1, e₂, h2, e₃, h3, h12, h13, h23⟩ := H.inv.three
  by_contra hcon
  have hk : ∀ e ∈ mixedEdges K₀ c, e = {u, a} ∨ e = {u, b} := by
    intro e he
    by_contra hh
    push Not at hh
    exact hcon ⟨τ e, Set.mem_image_of_mem τ he, fun h => hh.1 (H.inv.tau_inj he H.hAm h),
      fun h => hh.2 (H.inv.tau_inj he H.hBm h)⟩
  rcases hk e₁ h1 with rfl | rfl <;> rcases hk e₂ h2 with rfl | rfl <;> rcases hk e₃ h3 with rfl | rfl <;>
    simp_all

lemma choose_positions : ∃ qC qD, TwoInsert (τ '' mixedEdges K₀ c) (τ {u, a}) (τ {u, b}) qC qD := by
  obtain ⟨qC, hC⟩ := exists_right H.hside.2.2.1
  obtain ⟨qD, hD⟩ := exists_right (omg_ne_neg hC).2.2.symm
  exact ⟨qC, qD, ⟨H.hside, H.third_elem, hC, hD⟩⟩

end StepHyp

end Laminar
