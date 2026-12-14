/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallStep3
import Laminar.DiskBallFrontier

/-! # Laminar, layer 6 (batch 3): one stacking step, the new map

The new positions and the glued map, with their continuity, injectivity and image. -/

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- The new positions: the new edges `pa, pb` go to `qC, qD`. -/
def tauNew (p a b : Fin n) (τ : Finset (Fin n) → ℝ) (qC qD : ℝ) (e : Finset (Fin n)) : ℝ :=
  if e = {p, a} then qC else if e = {p, b} then qD else τ e

open scoped Classical in
/-- The glued map: the old map on the old stage, the model of the new tile elsewhere. -/
def phiNew (X : Config n 3) (hgp : GeneralPosition X) {c : Fin n → Bool} {p u a b : Fin n}
    (hR : Roles c p u a b) (K₀ : Finset (Finset (Fin n))) (Φ : (Fin 3 → ℝ) → Pl) (qA qB qC qD : ℝ)
    (x : Fin 3 → ℝ) : Pl :=
  if x ∈ levelDisk X K₀ c then Φ x else Psi X hgp hR qA qB qC qD x

namespace StepHyp
variable {X : Config n 3} {c : Fin n → Bool} {Kf : Finset (Finset (Fin n))} {S F : Finset (Fin n)}
  {K₀ : Finset (Finset (Fin n))} {p u a b : Fin n} {τ : Finset (Fin n) → ℝ} {Φ : (Fin 3 → ℝ) → Pl}
  (H : StepHyp X c Kf S F K₀ p u a b τ Φ) {qC qD : ℝ}
  (hti : TwoInsert (τ '' mixedEdges K₀ c) (τ {u, a}) (τ {u, b}) qC qD)
include H hti

lemma tauNew_C : tauNew p a b τ qC qD {p, a} = qC := by simp [tauNew]

lemma tauNew_D : tauNew p a b τ qC qD {p, b} = qD := by simp [tauNew, H.CD_ne.symm]

lemma tauNew_old {e : Finset (Fin n)} (he : e ∈ mixedEdges K₀ c) : tauNew p a b τ qC qD e = τ e := by
  have h1 : e ≠ {p, a} := fun h => H.C_notin (h ▸ he)
  have h2 : e ≠ {p, b} := fun h => H.D_notin (h ▸ he)
  simp [tauNew, h1, h2]

lemma tauNew_image : tauNew p a b τ qC qD '' mixedEdges (insert (insert p F) K₀) c =
    insert qD (insert qC (τ '' mixedEdges K₀ c)) := by
  rw [H.hE, Set.image_insert_eq, Set.image_insert_eq, H.tauNew_C hti, H.tauNew_D hti]
  have : tauNew p a b τ qC qD '' mixedEdges K₀ c = τ '' mixedEdges K₀ c :=
    Set.image_congr fun e he => H.tauNew_old hti he
  rw [this, Set.insert_comm]

lemma tauNew_inj : Set.InjOn (tauNew p a b τ qC qD) (mixedEdges (insert (insert p F) K₀) c) := by
  have hC := hti.fresh_C
  have hD := hti.fresh_D
  have hCD := hti.ne_CD
  rw [H.hE]
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff] at hx hy
  rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
  · rfl
  · rw [H.tauNew_C hti, H.tauNew_D hti] at hxy; exact absurd hxy hCD
  · rw [H.tauNew_C hti, H.tauNew_old hti hy] at hxy
    exact absurd (hxy ▸ Set.mem_image_of_mem τ hy) hC
  · rw [H.tauNew_C hti, H.tauNew_D hti] at hxy; exact absurd hxy.symm hCD
  · rfl
  · rw [H.tauNew_D hti, H.tauNew_old hti hy] at hxy
    exact absurd (hxy ▸ Set.mem_insert_of_mem qC (Set.mem_image_of_mem τ hy)) hD
  · rw [H.tauNew_C hti, H.tauNew_old hti hx] at hxy
    exact absurd (hxy.symm ▸ Set.mem_image_of_mem τ hx) hC
  · rw [H.tauNew_D hti, H.tauNew_old hti hx] at hxy
    exact absurd (hxy.symm ▸ Set.mem_insert_of_mem qC (Set.mem_image_of_mem τ hx)) hD
  · rw [H.tauNew_old hti hx, H.tauNew_old hti hy] at hxy
    exact H.inv.tau_inj hx hy hxy

section Glue
variable (hgp : GeneralPosition X)
include hgp

lemma levelDisk_new : levelDisk X (insert (insert p F) K₀) c =
    tileLevel X (roleTile p u a b) c ∪ levelDisk X K₀ c := by
  rw [levelDisk_insert, H.hT]

lemma phiNew_old {x : Fin 3 → ℝ} (hx : x ∈ levelDisk X K₀ c) :
    phiNew X hgp H.roles K₀ Φ (τ {u, a}) (τ {u, b}) qC qD x = Φ x := by
  simp [phiNew, hx]

lemma phiNew_new {x : Fin 3 → ℝ} (hx : x ∈ tileLevel X (roleTile p u a b) c) :
    phiNew X hgp H.roles K₀ Φ (τ {u, a}) (τ {u, b}) qC qD x =
      Psi X hgp H.roles (τ {u, a}) (τ {u, b}) qC qD x := by
  by_cases hL : x ∈ levelDisk X K₀ c
  · rw [H.phiNew_old hti hgp hL]
    exact H.compat hgp (H.inter_face hgp hx hL)
  · simp [phiNew, hL]

lemma phiNew_cont : ContinuousOn (phiNew X hgp H.roles K₀ Φ (τ {u, a}) (τ {u, b}) qC qD)
    (levelDisk X (insert (insert p F) K₀) c) := by
  rw [H.levelDisk_new hti hgp]
  apply ContinuousOn.union_of_isClosed
  · exact ((Psi_continuous X hgp H.roles _ _ qC qD).continuousOn).congr fun x hx => H.phiNew_new hti hgp hx
  · exact H.inv.cont.congr fun x hx => H.phiNew_old hti hgp hx
  · exact (tileLevel_isCompact X _ c).isClosed
  · exact (levelDisk_isCompact X K₀ c).isClosed

/-- A point of the new tile with the image of an old point is on the old stage. -/
lemma cross_old {x y : Fin 3 → ℝ} (hx : x ∈ levelDisk X K₀ c) (hy : y ∈ tileLevel X (roleTile p u a b) c)
    (hxy : Φ x = Psi X hgp H.roles (τ {u, a}) (τ {u, b}) qC qD y) : y ∈ levelDisk X K₀ c := by
  have hrange : Φ x ∈ convexHull ℝ (parab '' (τ '' mixedEdges K₀ c)) := by
    rw [← H.inv.range]; exact ⟨x, hx, rfl⟩
  have hnn := hull_chordL_nonneg H.hside _ hrange
  rw [hxy] at hnn
  have := (Psi_nonpos X hgp H.roles hti.quad hy).2 hnn
  exact H.face_sub_old (H.roles.face_of_tw_zero X hgp hy this |> fun hh => by rw [H.hFF]; exact hh)

lemma phiNew_inj : Set.InjOn (phiNew X hgp H.roles K₀ Φ (τ {u, a}) (τ {u, b}) qC qD)
    (levelDisk X (insert (insert p F) K₀) c) := by
  rw [H.levelDisk_new hti hgp]
  have hq := hti.quad
  have key : ∀ x ∈ tileLevel X (roleTile p u a b) c ∪ levelDisk X K₀ c,
      (x ∈ levelDisk X K₀ c ∧ phiNew X hgp H.roles K₀ Φ (τ {u, a}) (τ {u, b}) qC qD x = Φ x) ∨
      (x ∈ tileLevel X (roleTile p u a b) c ∧ x ∉ levelDisk X K₀ c ∧
        phiNew X hgp H.roles K₀ Φ (τ {u, a}) (τ {u, b}) qC qD x =
          Psi X hgp H.roles (τ {u, a}) (τ {u, b}) qC qD x) := by
    intro x hx
    by_cases hL : x ∈ levelDisk X K₀ c
    · exact Or.inl ⟨hL, H.phiNew_old hti hgp hL⟩
    · have hQ : x ∈ tileLevel X (roleTile p u a b) c := hx.resolve_right hL
      exact Or.inr ⟨hQ, hL, H.phiNew_new hti hgp hQ⟩
  intro x hx y hy hxy
  rcases key x hx with ⟨hxL, hx1⟩ | ⟨hxQ, hxL, hx1⟩ <;> rcases key y hy with ⟨hyL, hy1⟩ | ⟨hyQ, hyL, hy1⟩
  · rw [hx1, hy1] at hxy; exact H.inv.inj hxL hyL hxy
  · rw [hx1, hy1] at hxy; exact absurd (H.cross_old hti hgp hxL hyQ hxy) hyL
  · rw [hx1, hy1] at hxy; exact absurd (H.cross_old hti hgp hyL hxQ hxy.symm) hxL
  · rw [hx1, hy1] at hxy; exact Psi_injOn X hgp H.roles hq hxQ hyQ hxy

lemma phiNew_range : phiNew X hgp H.roles K₀ Φ (τ {u, a}) (τ {u, b}) qC qD ''
    levelDisk X (insert (insert p F) K₀) c =
      convexHull ℝ (parab '' (tauNew p a b τ qC qD '' mixedEdges (insert (insert p F) K₀) c)) := by
  rw [H.levelDisk_new hti hgp, H.tauNew_image hti, hti.hull_eq, Set.image_union]
  have e1 : phiNew X hgp H.roles K₀ Φ (τ {u, a}) (τ {u, b}) qC qD '' tileLevel X (roleTile p u a b) c =
      Psi X hgp H.roles (τ {u, a}) (τ {u, b}) qC qD '' tileLevel X (roleTile p u a b) c :=
    Set.image_congr fun x hx => H.phiNew_new hti hgp hx
  have e2 : phiNew X hgp H.roles K₀ Φ (τ {u, a}) (τ {u, b}) qC qD '' levelDisk X K₀ c =
      Φ '' levelDisk X K₀ c := Set.image_congr fun x hx => H.phiNew_old hti hgp hx
  rw [e1, e2, Psi_image X hgp H.roles hti.quad, H.inv.range]
  ext z
  simp only [Set.mem_union]
  tauto

end Glue

end StepHyp

end Laminar
