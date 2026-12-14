/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BisectionAffine
noncomputable section
namespace Laminar
variable {n k : ℕ}

def cellPull (C : Finset (Fin n)) (hC : C.card = k + 2) (F : Finset (Fin n)) : Finset (Fin (k+2)) :=
  Finset.univ.filter fun i => C.orderEmbOfFin hC i ∈ F

lemma cellPull_image (C : Finset (Fin n)) (hC : C.card = k+2) (F : Finset (Fin n)) (hF : F ⊆ C) :
    (cellPull C hC F).image (C.orderEmbOfFin hC) = F := by
  classical
  ext a
  constructor
  · rintro ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hi).2
  · intro ha
    obtain ⟨i, rfl⟩ : a ∈ Set.range (C.orderEmbOfFin hC) := by
      rw [Finset.range_orderEmbOfFin]; exact hF ha
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩

lemma cellPull_card (C : Finset (Fin n)) (hC : C.card = k+2) (F : Finset (Fin n)) (hF : F ⊆ C) :
    (cellPull C hC F).card = F.card := by
  calc
    _ = ((cellPull C hC F).image (C.orderEmbOfFin hC)).card :=
      (Finset.card_image_of_injective _ (C.orderEmbOfFin hC).injective).symm
    _ = F.card := congrArg Finset.card (cellPull_image C hC F hF)

lemma cellPull_hull (X : Config n k) (C : Finset (Fin n)) (hC : C.card = k+2)
    (F : Finset (Fin n)) (hF : F ⊆ C) :
    convexHull ℝ (cellConfig X C hC '' (cellPull C hC F : Set (Fin (k+2)))) =
      convexHull ℝ (X '' (F : Set (Fin n))) := by
  have he := cellPull_image C hC F hF
  conv_rhs => rw [← he, Finset.coe_image, Set.image_image]
  rfl

lemma cell_forall (C : Finset (Fin n)) (hC : C.card = k+2) (P : Fin n → Prop) :
    (∀ i : Fin (k+2), P (C.orderEmbOfFin hC i)) ↔ ∀ a ∈ C, P a := by
  constructor
  · intro h a ha
    obtain ⟨i, rfl⟩ : a ∈ Set.range (C.orderEmbOfFin hC) := by
      rw [Finset.range_orderEmbOfFin]; exact ha
    exact h i
  · intro h i
    exact h _ (C.orderEmbOfFin_mem hC i)

lemma cell_exists (C : Finset (Fin n)) (hC : C.card = k+2) (P : Fin n → Prop) :
    (∃ i : Fin (k+2), P (C.orderEmbOfFin hC i)) ↔ ∃ a ∈ C, P a := by
  constructor
  · rintro ⟨i, hi⟩; exact ⟨_, C.orderEmbOfFin_mem hC i, hi⟩
  · rintro ⟨a, ha, hp⟩
    obtain ⟨i, rfl⟩ : a ∈ Set.range (C.orderEmbOfFin hC) := by
      rw [Finset.range_orderEmbOfFin]; exact ha
    exact ⟨i, hp⟩

lemma splitWitness_pull (X : Config n k) (C : Finset (Fin n)) (hC : C.card = k+2)
    (inh : Finset (Finset (Fin n))) (hinh : ∀ F ∈ inh, F ⊆ C)
    (τ : Finset (Fin n)) (hτ : τ ⊆ C) (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) :
    SplitWitness (cellConfig X C hC) Finset.univ (cellInh C hC inh) (cellPull C hC τ) g ↔
      SplitWitness X C inh τ g := by
  classical
  have hz : (∀ i ∈ cellPull C hC τ, g (cellConfig X C hC i) = 0) ↔ ∀ a ∈ τ, g (X a) = 0 := by
    simp only [cellPull, Finset.mem_filter, Finset.mem_univ, true_and, cellConfig]
    rw [cell_forall C hC (fun a => a ∈ τ → g (X a) = 0)]
    exact ⟨fun h a ha => h a (hτ ha) ha, fun h a _ ha => h a ha⟩
  have hp : (∃ i ∈ (Finset.univ : Finset (Fin (k+2))), 0 < g (cellConfig X C hC i)) ↔ ∃ a ∈ C, 0 < g (X a) := by
    simpa only [Finset.mem_univ, true_and, cellConfig] using cell_exists C hC (fun a => 0 < g (X a))
  have hn : (∃ i ∈ (Finset.univ : Finset (Fin (k+2))), g (cellConfig X C hC i) < 0) ↔ ∃ a ∈ C, g (X a) < 0 := by
    simpa only [Finset.mem_univ, true_and, cellConfig] using cell_exists C hC (fun a => g (X a) < 0)
  have hf : (∀ F ∈ cellInh C hC inh, ∀ y ∈ intrinsicInterior ℝ
      (convexHull ℝ (cellConfig X C hC '' (F : Set (Fin (k+2))))), g y ≠ 0) ↔
      ∀ F ∈ inh, ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ (X '' (F : Set (Fin n)))), g y ≠ 0 := by
    constructor
    · intro h F hF
      have hm : cellPull C hC F ∈ cellInh C hC inh := Finset.mem_image.mpr ⟨F, hF, rfl⟩
      simpa only [cellPull_hull X C hC F (hinh F hF)] using h _ hm
    · intro h F hF
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF
      change ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ (cellConfig X C hC '' (cellPull C hC G : Set (Fin (k+2))))), g y ≠ 0
      rw [cellPull_hull X C hC G (hinh G hG)]
      exact h G hG
  simp only [SplitWitness, Finset.subset_univ, true_and, hτ, cellPull_card C hC τ hτ, hz, hp, hn, hf]

lemma terminal_cell_iff (X : Config n k) (C : Finset (Fin n)) (hC : C.card = k+2)
    (inh : Finset (Finset (Fin n))) (hinh : ∀ F ∈ inh, F ⊆ C) :
    Terminal X C inh ↔ Terminal (cellConfig X C hC) Finset.univ (cellInh C hC inh) := by
  classical
  constructor
  · intro ht τ ⟨g, hg⟩
    let T := τ.image (C.orderEmbOfFin hC)
    have hT : T ⊆ C := by
      intro a ha; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact C.orderEmbOfFin_mem hC i
    have he : cellPull C hC T = τ := by
      ext i
      simp [cellPull, T, (C.orderEmbOfFin hC).injective.eq_iff]
    apply ht T
    refine ⟨g, (splitWitness_pull X C hC inh hinh T hT g).mp ?_⟩
    rwa [he]
  · intro ht τ ⟨g, hg⟩
    exact ht (cellPull C hC τ) ⟨g, (splitWitness_pull X C hC inh hinh τ hg.1 g).mpr hg⟩
end Laminar
