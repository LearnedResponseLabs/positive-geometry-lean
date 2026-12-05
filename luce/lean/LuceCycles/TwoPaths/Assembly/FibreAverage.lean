-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Assembly.ExceptionalMass
import LuceCycles.TwoPaths.Assembly.Rates
import LuceCycles.TwoPaths.FiniteCore.Proofs

open Equiv MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LuceCycles.TwoPaths.Assembly

def observedWindow {n : ℕ} (W : WindowData n) (π : Perm (Fin n)) (b : Fin n → ℕ) :
    WindowData n :=
  { W with b := b, rows := allottedPart (windowPart W.arr) π }

/-- Average an inequality of event masses over the initial data, as in lines 3542–3552. -/
private theorem average_window_bound {n : ℕ} {d : ℝ} (W : WindowData n)
    (hd : DeadlineFibres n W.arr d)
    (E F H : WindowData n → Set (Perm (Fin n))) (ε : ℝ)
    (h : ∀ b rows : Fin n → ℕ,
      let V := { W with b := b, rows := rows }
      (fibre V).Nonempty →
      chance (fibreLaw V) (E V) ≤
        (1 / 2 : ℝ) * chance (fibreLaw V) (F V) + chance (fibreLaw V) (H V) + ε) :
    let μ := deadlineLaw n W.arr d
    let event := fun (A : WindowData n → Set (Perm (Fin n))) =>
      {tx : DeadlineSample n | rankMap tx.1 ∈
        A (observedWindow W (rankMap tx.1) (deadlinesFrom (deadlineObservation tx)))}
    chance μ (event E) ≤ (1 / 2 : ℝ) * chance μ (event F) + chance μ (event H) + ε := by
  classical
  intro μ event
  let weight := fun (b : Fin n → Fin (n + 1)) (ρ : Fin n → Fin 3) =>
    chance μ {tx | finiteDeadlines tx = b ∧
      allottedPart (windowPart W.arr) (rankMap tx.1) = fun i => (ρ i).val}
  let V := fun (b : Fin n → Fin (n + 1)) (ρ : Fin n → Fin 3) =>
    { W with b := fun i => (b i).val, rows := fun i => (ρ i).val }
  have hs (A : WindowData n → Set (Perm (Fin n))) :
      chance μ (event A) = ∑ b, ∑ ρ, weight b ρ * chance (fibreLaw (V b ρ)) (A (V b ρ)) := by
    change chance μ {tx | rankMap tx.1 ∈
      A (observedWindow W (rankMap tx.1) (deadlinesFrom (deadlineObservation tx)))} = _
    rw [chance_eq_sum_fibres n W.arr d hd (fun π b => π ∈ A (observedWindow W π b))]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun ρ _ => ?_))
    apply congrArg (weight b ρ * ·)
    apply Tier2.chance_eq_on_support (Tier2.uniform_supported (fibre (V b ρ)))
    intro π hπ
    have hrows : allottedPart (windowPart W.arr) π = fun i => (ρ i).val := hπ.2.2
    simp only [Set.mem_setOf_eq, observedWindow, hrows, V]
  have htotal :
      (∑ b, ∑ ρ, weight b ρ * chance (fibreLaw (V b ρ)) Set.univ) = 1 := by
    rw [← hs (fun _ => Set.univ)]
    simp [event, chance]
  rw [hs E, hs F, hs H]
  calc
    _ ≤ ∑ b, ∑ ρ, weight b ρ * ((1 / 2 : ℝ) * chance (fibreLaw (V b ρ)) (F (V b ρ)) +
        chance (fibreLaw (V b ρ)) (H (V b ρ)) + ε * chance (fibreLaw (V b ρ)) Set.univ) := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro ρ _
      apply mul_le_mul_of_nonneg_left _ (Tier1.chance_nonneg _ _)
      by_cases hb : (fibre (V b ρ)).Nonempty
      · letI := isProbabilityMeasure_uniformOn (fibre (V b ρ)).toFinite hb
        have hu : chance (fibreLaw (V b ρ)) Set.univ = 1 := by
          change (uniformOn (fibre (V b ρ))).real Set.univ = 1
          simp
        rw [hu, mul_one]
        exact h _ _ hb
      · have hzero (A : Set (Perm (Fin n))) : chance (fibreLaw (V b ρ)) A = 0 := by
          rw [fibreLaw, Tier2.chance_uniform, Set.not_nonempty_iff_eq_empty.mp hb]
          simp
        simp only [hzero, mul_zero, add_zero, le_refl]
    _ = _ := by
      simp_rw [mul_add, mul_left_comm (weight _ _) (1 / 2 : ℝ),
        mul_left_comm (weight _ _) ε, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [htotal, mul_one]

def failedTests {n : ℕ} (W : WindowData n) (π : Perm (Fin n)) : Prop :=
  ¬ UpperDeadlines W.arr W.R (secondaryLength W.arr W.w) W.b ∨ π ∈ WindowFail W

def exceptionalWindow {n : ℕ} (a : ℝ) (W : WindowData n) : Set (Perm (Fin n)) :=
  {π | respectsDeadlines W.b π ∧ (failedTests W π ∨ (goodStartCount W : ℝ) < a)}

private theorem bound_on_fibre {n : ℕ} (V : WindowData n) {s₁ : ℕ} {a η : ℝ}
    (hR : 0 < V.R) (hw : 3 ≤ V.w) (hp : 0 < V.p₀) (hp₂ : V.p₀ ≤ 2)
    (hrange : WindowRange V s₁) (hf : (fibre V).Nonempty)
    (hη : 0 ≤ η)
    (hδ : η ≤ intervalBound V.arr V.p₀ V.w (primaryLength V.w) (secondaryLength V.arr V.w))
    (hδ₁ : intervalBound V.arr V.p₀ V.w (primaryLength V.w) (secondaryLength V.arr V.w) ≤ 1) :
    chance (fibreLaw V) {π | π.SameCycle V.mark₁ V.mark₂} ≤
      (1 / 2 : ℝ) * chance (fibreLaw V) (ClosedAtStart V)ᶜ +
      chance (fibreLaw V) (exceptionalWindow a V) +
      (mergerBound V.arr V.p₀ V.w V.N V.R + Real.exp (-(a * η))) := by
  letI : IsProbabilityMeasure (fibreLaw V) := isProbabilityMeasure_uniformOn (fibre V).toFinite hf
  have hs : SupportedBy (fibreLaw V) (fibre V) := Tier2.uniform_supported _
  have htrivial (hb : ∀ π ∈ fibre V, π ∈ exceptionalWindow a V) :
      chance (fibreLaw V) {π | π.SameCycle V.mark₁ V.mark₂} ≤
        (1 / 2 : ℝ) * chance (fibreLaw V) (ClosedAtStart V)ᶜ +
        chance (fibreLaw V) (exceptionalWindow a V) +
        (mergerBound V.arr V.p₀ V.w V.N V.R + Real.exp (-(a * η))) := by
    have hone : chance (fibreLaw V) (exceptionalWindow a V) = 1 := by
      rw [Tier2.chance_eq_on_support (F := Set.univ) hs
        (fun π hπ => iff_of_true (hb π hπ) (Set.mem_univ π))]
      simp [chance]
    rw [hone]
    have hmerger := merger_bound_nonnegative V.arr hp (by linarith : 0 < V.w) V.N V.R
    linarith [Tier1.chance_le_one (fibreLaw V) {π | π.SameCycle V.mark₁ V.mark₂},
      Tier1.chance_nonneg (fibreLaw V) (ClosedAtStart V)ᶜ, Real.exp_pos (-(a * η))]
  by_cases hu : UpperDeadlines V.arr V.R (secondaryLength V.arr V.w) V.b
  · by_cases hg : a ≤ (goodStartCount V : ℝ)
    · have hfinit := finite_core V s₁ ⌈a⌉₊ hR hw hp hp₂ hrange hf (Nat.ceil_le.mpr hg) hu
      have hpow := survival_power_le hη hδ hδ₁ (Nat.le_ceil a)
      have hfail : chance (fibreLaw V) (WindowFail V) ≤
          chance (fibreLaw V) (exceptionalWindow a V) :=
        Tier2.chance_le_on_support hs (fun _ hπ => ⟨hπ.2.2.1, Or.inl (Or.inr hπ.1)⟩)
      rw [chance_complement (fibreLaw V) (ClosedAtStart V).toFinite.measurableSet]
      linarith
    · exact htrivial fun _ hπ => ⟨hπ.2.1, Or.inr (lt_of_not_ge hg)⟩
  · exact htrivial fun _ hπ => ⟨hπ.2.1, Or.inl (Or.inl hu)⟩

theorem bound_after_averaging {n : ℕ} {d : ℝ} (W : WindowData n) {s₁ : ℕ} {a η : ℝ}
    (hd : DeadlineFibres n W.arr d)
    (hR : 0 < W.R) (hw : 3 ≤ W.w) (hp : 0 < W.p₀) (hp₂ : W.p₀ ≤ 2)
    (hrange : WindowRange W s₁) (hη : 0 ≤ η)
    (hδ : η ≤ intervalBound W.arr W.p₀ W.w (primaryLength W.w) (secondaryLength W.arr W.w))
    (hδ₁ : intervalBound W.arr W.p₀ W.w (primaryLength W.w) (secondaryLength W.arr W.w) ≤ 1) :
    let μ := deadlineLaw n W.arr d
    chance μ {tx | (rankMap tx.1).SameCycle W.mark₁ W.mark₂} ≤
      (1 / 2 : ℝ) * (1 - chance μ {tx | ClosedComponent
        (cutGraph W.arr (W.s₂ + W.R) (deadlinesFrom (deadlineObservation tx)) (rankMap tx.1))
        W.mark₁}) +
      chance μ {tx | rankMap tx.1 ∈ exceptionalWindow a
        (observedWindow W (rankMap tx.1) (deadlinesFrom (deadlineObservation tx)))} +
      (mergerBound W.arr W.p₀ W.w W.N W.R + Real.exp (-(a * η))) := by
  intro μ
  have h := average_window_bound W hd (fun V => {π | π.SameCycle V.mark₁ V.mark₂})
    (fun V => (ClosedAtStart V)ᶜ) (exceptionalWindow a)
    (mergerBound W.arr W.p₀ W.w W.N W.R + Real.exp (-(a * η)))
    (fun b rows hf => bound_on_fibre (a := a) { W with b := b, rows := rows }
      hR hw hp hp₂ hrange hf hη hδ hδ₁)
  let closed : Set (DeadlineSample n) := {tx | ClosedComponent
    (cutGraph W.arr (W.s₂ + W.R) (deadlinesFrom (deadlineObservation tx)) (rankMap tx.1)) W.mark₁}
  change _ ≤ (1 / 2 : ℝ) * (1 - chance μ closed) + _ + _
  rw [← chance_complement μ (measurable_clock_event
    (fun π b => ClosedComponent (cutGraph W.arr (W.s₂ + W.R) b π) W.mark₁))]
  exact h

end LuceCycles.TwoPaths.Assembly
