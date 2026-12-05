-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Statements.Section11
import LuceCycles.Tier1.CycleFacts

open Equiv Equiv.Perm MeasureTheory
open scoped BigOperators

namespace LuceCycles.Tier3

theorem chance_map_discrete {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (μ : Measure α) (f : α → β) (E : Set β) :
    chance (μ.map f) E = chance μ (f ⁻¹' E) :=
  map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete

theorem chance_le_of_ae_imp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {E F : Set α} (h : ∀ᵐ x ∂μ, x ∈ E → x ∈ F) :
    chance μ E ≤ chance μ F :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

private theorem directional_weaken {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [DecidableEq α] {μ : Measure Ω} {f : Ω → Perm α} {coord : α → ℕ}
    {w a A C B : ℝ} (h : DirectionalBounds μ f coord w A C)
    (ha : a ≤ A) (hC : C ≤ B) (hB : 0 ≤ B) :
    DirectionalBounds μ f coord w a B := by
  intro v H
  have hExp : C * Real.exp (-A * H / w ^ 2) ≤ B * Real.exp (-a * H / w ^ 2) := by
    refine (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le).trans ?_
    gcongr
  exact ⟨(h v H).1.trans hExp, (h v H).2.trans hExp⟩

/-- The directional bounds with one pair of constants across all widths. -/
theorem directional_all_widths (hWide : Statements.lem_directional)
    (hBounded : Statements.lem_bounded_tails) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (m : ℕ) (d : ℝ), 2 ≤ m → slopeRange d →
      DirectionalBounds (permLaw m .fastFirst d) id index (width d) a C ∧
      DirectionalBounds (twoCopies m d) (fun uv => twoColour uv.1 uv.2)
        (index ∘ layer) (width d) a C := by
  obtain ⟨w₁, a₁, C₁, _, ha₁, hC₁, h₁⟩ := hWide
  obtain ⟨_, _, _, _, _, a₂, C₂, ha₂, hC₂, h₂⟩ := hBounded w₁
  refine ⟨min a₁ a₂, max C₁ C₂, lt_min ha₁ ha₂, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro m d hm hd
  by_cases hw : w₁ ≤ width d
  · obtain ⟨hF, hT⟩ := h₁ m d hm hd hw
    exact ⟨directional_weaken hF (min_le_left _ _) (le_max_left _ _) (by positivity),
      directional_weaken hT (min_le_left _ _) (le_max_left _ _) (by positivity)⟩
  · have hOne : 1 ≤ width d := by
      simpa only [width, inv_one] using inv_anti₀ hd.1 hd.2
    obtain ⟨hF, hT⟩ := h₂ m d hm hd hOne (le_of_not_ge hw)
    exact ⟨directional_weaken hF (min_le_right _ _) (le_max_right _ _) (by positivity),
      directional_weaken hT (min_le_right _ _) (le_max_right _ _) (by positivity)⟩

private theorem cycle_long_or_directional {α : Type*} [Fintype α] [DecidableEq α]
    (coord : α → ℕ) (colour : α → Bool) (hinj : Function.Injective (fun i => (colour i, coord i)))
    (σ : Perm α) (v : α) (H : ℕ) (h : 4 * H < cycleLength σ v) :
    (∃ u ∈ markedCycle σ v, coord v + H ≤ coord u) ∨
      (∃ u ∈ markedCycle σ v, (coord u : ℤ) ≤ (coord v : ℤ) - H) := by
  classical
  by_contra! hn
  let K := markedCycle σ v
  let lo := coord v - H
  have hRange (u : K) : lo ≤ coord u ∧ coord u - lo < 2 * H := by
    have hHi := hn.1 u u.property
    have hLo := hn.2 u u.property
    dsimp [lo]
    omega
  let f (u : K) : Bool × Fin (2 * H) := (colour u, ⟨coord u - lo, (hRange u).2⟩)
  have hInj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply hinj
    have h₁ := congrArg Prod.fst hab
    have h₂ := congrArg (fun p : Bool × Fin (2 * H) => p.2.val) hab
    change coord a - lo = coord b - lo at h₂
    have ha := (hRange a).1
    have hb := (hRange b).1
    change colour (a : α) = colour (b : α) at h₁
    apply Prod.ext h₁
    change coord a = coord b
    omega
  have hc := Fintype.card_le_of_injective f hInj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hc
  change 4 * H < K.card at h
  omega

theorem cycle_tail_of_directions {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [DecidableEq α] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Perm α}
    {coord : α → ℕ} (colour : α → Bool) (hinj : Function.Injective (fun i => (colour i, coord i)))
    {w a C : ℝ} (hw : 1 ≤ w) (ha : 0 < a) (_hC : 0 < C) (h : DirectionalBounds μ f coord w a C)
    (v : α) (x : ℝ) (hx : 1 ≤ x) :
    chance μ {ω | x * w ^ 2 < (cycleLength (f ω) v : ℝ)} ≤
      (max 1 (2 * C) * Real.exp a) * Real.exp (-(a / 4) * x) := by
  let y := x * w ^ 2
  let H := ⌊y / 4⌋₊
  have hw₂ : 1 ≤ w ^ 2 := by nlinarith
  have hw₀ : 0 < w ^ 2 := zero_lt_one.trans_le hw₂
  have hy : 0 ≤ y := mul_nonneg (zero_le_one.trans hx) (sq_nonneg _)
  have hH := Nat.floor_le (show 0 ≤ y / 4 by positivity)
  have hH' := Nat.lt_floor_add_one (y / 4)
  let E : Set Ω := {ω | ∃ u ∈ markedCycle (f ω) v, coord v + H ≤ coord u}
  let F : Set Ω := {ω | ∃ u ∈ markedCycle (f ω) v, (coord u : ℤ) ≤ (coord v : ℤ) - H}
  have hSub : {ω | y < (cycleLength (f ω) v : ℝ)} ⊆ E ∪ F := by
    intro ω hω
    apply cycle_long_or_directional coord colour hinj (f ω) v H
    have h₀ : (4 : ℝ) * H ≤ y := by linarith
    exact_mod_cast h₀.trans_lt hω
  have hexp : -a * (H : ℝ) / w ^ 2 ≤ a - (a / 4) * x := by
    apply (div_le_iff₀ hw₀).mpr
    have hh : -a * (H : ℝ) ≤ a - a * (y / 4) := by nlinarith
    have he : a ≤ a * w ^ 2 := le_mul_of_one_le_right ha.le hw₂
    dsimp [y] at hh
    nlinarith
  calc
    _ ≤ chance μ E + chance μ F := (Tier1.chance_mono _ hSub).trans (measureReal_union_le _ _)
    _ ≤ (2 * C) * Real.exp (-a * H / w ^ 2) := by
      linarith [add_le_add (h v H).1 (h v H).2]
    _ ≤ _ := by
      rw [mul_assoc (max 1 (2 * C)), ← Real.exp_add]
      apply mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by linarith [hexp]))
        (Real.exp_pos _).le (by positivity)

theorem first_colour_injective (m : ℕ) :
    Function.Injective (fun i : Fin m => (false, index i)) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Prod.snd hij
  change i.val + 1 = j.val + 1 at h
  omega

def colour {m : ℕ} (i : Coloured m) : Bool := i.elim (fun _ => false) (fun _ => true)

theorem colour_layer_injective (m : ℕ) :
    Function.Injective (fun i : Coloured m => (colour i, index (layer i))) := by
  rintro (i | i) (j | j) h
  · have hi := congrArg Prod.snd h
    exact congrArg Sum.inl (first_colour_injective m (Prod.ext rfl hi))
  · exact Bool.noConfusion (congrArg Prod.fst h)
  · exact Bool.noConfusion (congrArg Prod.fst h)
  · have hi := congrArg Prod.snd h
    exact congrArg Sum.inr (first_colour_injective m (Prod.ext rfl hi))

end LuceCycles.Tier3
