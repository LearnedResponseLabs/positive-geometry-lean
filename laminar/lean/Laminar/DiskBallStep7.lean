/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallStep6

/-! # Laminar, layer 6 (batch 3): one stacking step, the invariant of the new stage -/

noncomputable section
namespace Laminar
variable {n : ℕ}

namespace StepHyp
variable {X : Config n 3} {c : Fin n → Bool} {Kf : Finset (Finset (Fin n))} {S F : Finset (Fin n)}
  {K₀ : Finset (Finset (Fin n))} {p u a b : Fin n} {τ : Finset (Fin n) → ℝ} {Φ : (Fin 3 → ℝ) → Pl}
  (H : StepHyp X c Kf S F K₀ p u a b τ Φ) {qC qD : ℝ}
  (hti : TwoInsert (τ '' mixedEdges K₀ c) (τ {u, a}) (τ {u, b}) qC qD) (hgp : GeneralPosition X)
include H hti hgp

lemma aff_AC : AffPair X (phiNew X hgp H.roles K₀ Φ (τ {u, a}) (τ {u, b}) qC qD) (tauNew p a b τ qC qD)
    {u, a} {p, a} := by
  intro θ h0 h1
  rw [emidE_pair X H.roles.ua, emidE_pair X H.roles.pa,
    H.phiNew_new hti hgp (H.roles.mem_AC X hgp h0 h1), H.tauNew_old hti H.hAm, H.tauNew_C hti]
  exact H.roles.Psi_side_AC X hgp _ _ qC qD θ h0 h1

lemma aff_CD : AffPair X (phiNew X hgp H.roles K₀ Φ (τ {u, a}) (τ {u, b}) qC qD) (tauNew p a b τ qC qD)
    {p, a} {p, b} := by
  intro θ h0 h1
  rw [emidE_pair X H.roles.pa, emidE_pair X H.roles.pb,
    H.phiNew_new hti hgp (H.roles.mem_CD X hgp h0 h1), H.tauNew_C hti, H.tauNew_D hti]
  exact H.roles.Psi_side_CD X hgp _ _ qC qD θ h0 h1

lemma aff_DB : AffPair X (phiNew X hgp H.roles K₀ Φ (τ {u, a}) (τ {u, b}) qC qD) (tauNew p a b τ qC qD)
    {p, b} {u, b} := by
  intro θ h0 h1
  rw [emidE_pair X H.roles.pb, emidE_pair X H.roles.ub,
    H.phiNew_new hti hgp (H.roles.mem_DB X hgp h0 h1), H.tauNew_D hti, H.tauNew_old hti H.hBm]
  exact H.roles.Psi_side_DB X hgp _ _ qC qD θ h0 h1

lemma aff_new : ∀ F' ∈ boundaryFaces (insert (insert p F) K₀), ∀ e ∈ mixedEdges (insert (insert p F) K₀) c,
    ∀ e' ∈ mixedEdges (insert (insert p F) K₀) c, e ⊆ F' → e' ⊆ F' → e ≠ e' →
    AffPair X (phiNew X hgp H.roles K₀ Φ (τ {u, a}) (τ {u, b}) qC qD) (tauNew p a b τ qC qD) e e' := by
  intro F' hF' e he e' he' hef hef' hne
  rw [H.bfK] at hF'
  rcases hF' with rfl | rfl | rfl | ⟨hold, hneF⟩
  · rcases H.pairs_F1 e he hef with rfl | rfl <;> rcases H.pairs_F1 e' he' hef' with rfl | rfl
    · exact absurd rfl hne
    · exact H.aff_AC hti hgp
    · exact (H.aff_AC hti hgp).symm
    · exact absurd rfl hne
  · rcases H.pairs_F2 e he hef with rfl | rfl <;> rcases H.pairs_F2 e' he' hef' with rfl | rfl
    · exact absurd rfl hne
    · exact H.aff_CD hti hgp
    · exact (H.aff_CD hti hgp).symm
    · exact absurd rfl hne
  · rcases H.pairs_F3 e he hef with rfl | rfl <;> rcases H.pairs_F3 e' he' hef' with rfl | rfl
    · exact absurd rfl hne
    · exact H.aff_DB hti hgp
    · exact (H.aff_DB hti hgp).symm
    · exact absurd rfl hne
  · have heE := H.old_edge_of_sub hold he hef
    have he'E := H.old_edge_of_sub hold he' hef'
    have haff := H.inv.aff F' hold e heE e' he'E hef hef' hne
    intro θ h0 h1
    have hz := H.lerp_mem_face heE he'E hef hef' h0 h1
    have hzL : (1 - θ) • emidE X e + θ • emidE X e' ∈ levelDisk X K₀ c := by
      obtain ⟨-, U, ⟨hU, hFU⟩, -⟩ := hold
      exact (disk_level_mono X hFU c |>.trans (tileLevel_subset_levelDisk X hU c)) hz
    rw [H.phiNew_old hti hgp hzL, H.tauNew_old hti heE, H.tauNew_old hti he'E]
    exact haff θ h0 h1

lemma three_new : ∃ e₁ ∈ mixedEdges (insert (insert p F) K₀) c, ∃ e₂ ∈ mixedEdges (insert (insert p F) K₀) c,
    ∃ e₃ ∈ mixedEdges (insert (insert p F) K₀) c, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ :=
  ⟨{p, a}, H.C_mem, {p, b}, H.D_mem, {u, a}, H.A_mem, H.CD_ne, H.ne_AC.symm, H.ne_AD.symm⟩

/-- **The invariant of the new stage.** -/
theorem inv_new : DiskInv X c (insert (insert p F) K₀) (tauNew p a b τ qC qD)
    (phiNew X hgp H.roles K₀ Φ (τ {u, a}) (τ {u, b}) qC qD) :=
  { tau_inj := H.tauNew_inj hti
    three := H.three_new hti hgp
    cont := H.phiNew_cont hti hgp
    inj := H.phiNew_inj hti hgp
    range := by
      rw [H.tauNew_image hti]
      have := H.phiNew_range hti hgp
      rwa [H.tauNew_image hti] at this
    side1 := H.side1_new hti
    side2 := H.side2_new hti
    aff := H.aff_new hti hgp }

end StepHyp

end Laminar
