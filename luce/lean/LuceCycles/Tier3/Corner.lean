-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Statements.Section09
import LuceCycles.Statements.Section04
import LuceCycles.Tier1.CycleFacts
import LuceCycles.Tier2.FiniteLaw
import Mathlib.NumberTheory.Harmonic.Bounds

open Equiv Equiv.Perm MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace LuceCycles.Tier3

private def slowLabels (n m : ℕ) : Arrangement → Set (Fin n)
  | .fastFirst => finalLabels n m
  | .fastLast => initialLabels n m

private theorem corner_rates {n m : ℕ} {d : ℝ} (hd : 0 ≤ d) (arr : Arrangement) (i : Fin n) :
    let base := Real.exp (-(d * ((n : ℝ) - 1)))
    base ≤ rate arr d i ∧
      (i ∈ slowLabels n m arr → rate arr d i ≤ Real.exp (d * m) * base) := by
  dsimp
  have hfin : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  rw [← Real.exp_add]
  cases arr with
  | fastFirst =>
    simp only [rate, eta, Real.exp_le_exp]
    refine ⟨neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hd), fun h => ?_⟩
    have hm : (n : ℝ) ≤ (i.val : ℝ) + m := by
      exact_mod_cast (show n ≤ i.val + m from by
        change n - m ≤ i.val at h
        omega)
    nlinarith [mul_nonneg hd (show 0 ≤ (i.val : ℝ) + m - n by linarith)]
  | fastLast =>
    simp only [rate, eta, Real.exp_le_exp]
    refine ⟨neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hd), fun h => ?_⟩
    have hm : (i.val : ℝ) ≤ m := by
      exact_mod_cast (show i.val ≤ m from Nat.le_of_lt h)
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hm)]

private theorem slowLabels_card (n m : ℕ) (hm : m ≤ n) (arr : Arrangement) :
    (slowLabels n m arr).ncard = m := by
  classical
  cases arr with
  | fastFirst =>
    have h : Set.BijOn (fun i : Fin m => (⟨n - m + i.val, by omega⟩ : Fin n))
        Set.univ (finalLabels n m) := by
      refine ⟨fun i _ => by change n - m ≤ n - m + i.val; omega, ?_, ?_⟩
      · intro i _ j _ hij
        have he := congrArg Fin.val hij
        exact Fin.ext (by dsimp at he; omega)
      · intro i hi
        change n - m ≤ i.val at hi
        refine ⟨⟨i.val - (n - m), by omega⟩, Set.mem_univ _, Fin.ext ?_⟩
        dsimp
        omega
    simpa [slowLabels, Set.ncard_univ] using h.ncard_eq.symm
  | fastLast =>
    have h : Set.BijOn (fun i : Fin m => (⟨i.val, i.isLt.trans_le hm⟩ : Fin n))
        Set.univ (initialLabels n m) := by
      refine ⟨fun i _ => i.isLt, fun i _ j _ hij => Fin.ext (congrArg (fun x : Fin n => x.val) hij), ?_⟩
      intro i hi
      exact ⟨⟨i.val, hi⟩, Set.mem_univ _, rfl⟩
    simpa [slowLabels, Set.ncard_univ] using h.ncard_eq.symm

private noncomputable def cornerObserve {n : ℕ} (arr : Arrangement) (m : ℕ)
    (σ : Perm (Fin n)) : PartialGraph n :=
  revealEdges σ (fun i j => ¬ (i ∈ slowLabels n m arr ∧ j ∈ initialLabels n (n - m)))

private theorem corner_completion {n m : ℕ} (arr : Arrangement) (σ τ : Perm (Fin n)) :
    τ ∈ completions (cornerObserve arr m σ) ↔ cornerObserve arr m τ = cornerObserve arr m σ := by
  classical
  let G := cornerObserve arr m σ
  constructor
  · intro hτ
    simp only [cornerObserve, revealEdges, PartialGraph.mk.injEq]
    funext i
    by_cases hi : i ∈ slowLabels n m arr ∧ σ i ∈ initialLabels n (n - m)
    · have hnone : FreeLabel G i := by simp [G, cornerObserve, revealEdges, FreeLabel, hi]
      have hslot := Tier2.image_freeSlot hτ hnone
      have ht : τ i ∈ initialLabels n (n - m) := by
        have he := hslot (σ.symm (τ i))
        by_contra hf
        apply he
        simp [cornerObserve, revealEdges, hf]
      simp [hi, ht]
    · have he : G.edge i = some (σ i) := by simp [G, cornerObserve, revealEdges, hi]
      have h := hτ i (σ i) he
      simp [h]
  · intro h
    rw [← h]
    intro i j hij
    simp only [cornerObserve, revealEdges] at hij
    split at hij
    · exact Option.some.inj hij
    · cases hij

private def remaining {n : ℕ} (σ : Perm (Fin n)) (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => k ≤ σ i

private theorem remaining_card {n : ℕ} (σ : Perm (Fin n)) (k : Fin n) :
    (remaining σ k).card = n - k.val := by
  have hi : (remaining σ k).map σ.toEmbedding = Finset.Ici k := by
    ext j
    simp only [remaining, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Finset.mem_Ici]
    exact ⟨fun ⟨i, hi, hj⟩ => hj ▸ hi, fun hj => ⟨σ.symm j, by simpa, σ.apply_symm_apply j⟩⟩
  rw [← Finset.card_map σ.toEmbedding, hi, Fin.card_Ici]

private noncomputable def remainingRate {n : ℕ} (θ : Fin n → ℝ)
    (σ : Perm (Fin n)) (k : Fin n) : ℝ :=
  ∑ i ∈ remaining σ k, θ i

private theorem remainingRate_eq {n : ℕ} (θ : Fin n → ℝ) (σ : Perm (Fin n)) (k : Fin n) :
    remainingRate θ σ k = ∑ j ∈ Finset.univ.filter (fun j => k ≤ j), θ (σ.symm j) := by
  classical
  simp only [remainingRate, remaining, Finset.sum_filter]
  simpa only [Equiv.apply_symm_apply] using
    (Equiv.sum_comp σ.symm (fun i => if k ≤ σ i then θ i else 0)).symm

private theorem corner_suffix_bound {n m : ℕ} (hm : m ≤ n) {d : ℝ} (hd : 0 ≤ d)
    (arr : Arrangement) (σ π τ : Perm (Fin n))
    (hπ : π ∈ completions (cornerObserve arr m σ))
    (hτ : τ ∈ completions (cornerObserve arr m σ)) (k : Fin n) :
    remainingRate (rate arr d) π k ≤
      remainingRate (rate arr d) τ k *
        Real.exp ((m : ℝ) * (Real.exp (d * m) - 1) / ((n : ℝ) - k.val)) := by
  classical
  let T := (slowLabels n m arr).toFinite.toFinset
  let base := Real.exp (-(d * ((n : ℝ) - 1)))
  let δ := Real.exp (d * m) - 1
  let θ := @rate n arr d
  have hbase : 0 < base := Real.exp_pos _
  have hδ : 0 ≤ δ := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hN : 0 < (n : ℝ) - k.val := sub_pos.mpr (by exact_mod_cast k.isLt)
  have hmin (i : Fin n) : base ≤ θ i := (corner_rates (m := m) hd arr i).1
  have hmax (i : Fin n) (hi : i ∈ T) : θ i - base ≤ δ * base := by
    have h := (corner_rates (m := m) hd arr i).2 ((Set.Finite.mem_toFinset _).mp hi)
    dsimp [θ, base, δ] at *
    linarith
  have hknown {i : Fin n} (hi : i ∉ T) : π i = τ i := by
    have his : i ∉ slowLabels n m arr := fun h => hi ((Set.Finite.mem_toFinset _).mpr h)
    have he : (cornerObserve arr m σ).edge i = some (σ i) := by
      simp [cornerObserve, revealEdges, his]
    exact (hπ i _ he).trans (hτ i _ he).symm
  have hT : (T.card : ℝ) = m := by
    exact_mod_cast (Set.ncard_eq_toFinset_card _).symm.trans (slowLabels_card n m hm arr)
  have hcount (ρ : Perm (Fin n)) : ((remaining ρ k).card : ℝ) = (n : ℝ) - k.val := by
    rw [remaining_card, Nat.cast_sub k.isLt.le]
  have hlo : ((n : ℝ) - k.val) * base ≤ remainingRate θ τ k := by
    rw [← hcount τ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => hmin i
  have hexp : (m : ℝ) * δ * base ≤
      remainingRate θ τ k * ((m : ℝ) * δ / ((n : ℝ) - k.val)) := by
    have he : (m : ℝ) * δ * base =
        (((n : ℝ) - k.val) * base) * ((m : ℝ) * δ / ((n : ℝ) - k.val)) := by
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right hlo (by positivity)
  let E (ρ : Perm (Fin n)) := remaining ρ k \ T
  let H (ρ : Perm (Fin n)) := remaining ρ k ∩ T
  have hE : E π = E τ := by
    ext i
    by_cases hi : i ∈ T
    · simp [E, hi]
    · simp [E, hi, remaining, hknown hi]
  have hsplit (ρ : Perm (Fin n)) :
      remainingRate θ ρ k = ((n : ℝ) - k.val) * base +
        (∑ i ∈ E ρ, (θ i - base)) + ∑ i ∈ H ρ, (θ i - base) := by
    have hu : E ρ ∪ H ρ = remaining ρ k := by
      ext i
      by_cases hi : i ∈ T <;> simp [E, H, hi]
    have hdj : Disjoint (E ρ) (H ρ) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).2
    rw [add_assoc, ← hcount ρ, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_union hdj, hu, Finset.sum_sub_distrib, remainingRate]
    ring
  have hHπ : (∑ i ∈ H π, (θ i - base)) ≤ (m : ℝ) * δ * base := by
    calc
      _ ≤ ∑ _i ∈ T, δ * base := by
        refine (Finset.sum_le_sum fun i hi => hmax i (Finset.mem_inter.mp hi).2).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right : H π ⊆ T)
          (fun _ _ _ => by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hT]; ring
  have hHτ : 0 ≤ ∑ i ∈ H τ, (θ i - base) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hmin i)
  have hdiff : remainingRate θ π k ≤ remainingRate θ τ k + (m : ℝ) * δ * base := by
    rw [hsplit π, hsplit τ, hE]
    linarith
  calc
    _ ≤ remainingRate θ τ k + (m : ℝ) * δ * base := hdiff
    _ ≤ remainingRate θ τ k * (1 + (m : ℝ) * δ / ((n : ℝ) - k.val)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [add_comm] using Real.add_one_le_exp ((m : ℝ) * δ / ((n : ℝ) - k.val)))
      (le_trans (by positivity) hlo)

private theorem harmonic_suffix (n : ℕ) :
    (∑ k : Fin n, ((n : ℝ) - k.val)⁻¹) ≤ 1 + Real.log n := by
  have h : (∑ k : Fin n, ((n : ℝ) - k.val)⁻¹) = (harmonic n : ℝ) := by
    rw [← Equiv.sum_comp Fin.revPerm, harmonic, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (Fin.rev i).val + (i.val + 1) = n := by
      simp only [Fin.val_rev]
      have := i.isLt
      omega
    push_cast
    congr 1
    simp only [Fin.revPerm_apply]
    have he : ((Fin.rev i).val : ℝ) + ((i.val : ℝ) + 1) = n := by exact_mod_cast hi
    linarith
  rw [h]
  exact harmonic_le_one_add_log n

private theorem corner_mass_bound {n m : ℕ} (hm : m ≤ n) {d : ℝ} (hd : 0 ≤ d)
    (arr : Arrangement) (σ π τ : Perm (Fin n))
    (hπ : π ∈ completions (cornerObserve arr m σ))
    (hτ : τ ∈ completions (cornerObserve arr m σ)) :
    plMass (rate arr d) π.symm ≤
      Real.exp ((m : ℝ) * (Real.exp (d * m) - 1) * (1 + Real.log n)) *
        plMass (rate arr d) τ.symm := by
  let θ := @rate n arr d
  let B := (m : ℝ) * (Real.exp (d * m) - 1)
  let R (ρ : Perm (Fin n)) := ∏ k, remainingRate θ ρ k
  let N := ∏ i : Fin n, θ i
  have hb : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  have hr (ρ : Perm (Fin n)) (k : Fin n) : 0 < remainingRate θ ρ k := by
    apply Finset.sum_pos (fun _ _ => Real.exp_pos _)
    exact ⟨ρ.symm k, by simp [remaining]⟩
  have hR (ρ : Perm (Fin n)) : 0 < R ρ := Finset.prod_pos fun k _ => hr ρ k
  have hN : 0 ≤ N := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hpl (ρ : Perm (Fin n)) : plMass θ ρ.symm = N / R ρ := by
    unfold plMass
    rw [Finset.prod_div_distrib, Equiv.prod_comp ρ.symm θ]
    simp only [R, N, remainingRate_eq]
  have hprod : R τ ≤ Real.exp (B * (1 + Real.log n)) * R π := by
    calc
      _ ≤ ∏ k : Fin n, remainingRate θ π k * Real.exp (B / ((n : ℝ) - k.val)) :=
        Finset.prod_le_prod (fun k _ => (hr τ k).le)
          (fun k _ => corner_suffix_bound hm hd arr σ τ π hτ hπ k)
      _ = R π * Real.exp (B * ∑ k : Fin n, ((n : ℝ) - k.val)⁻¹) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
        simp only [R, div_eq_mul_inv]
      _ ≤ _ := by
        rw [mul_comm (R π)]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (harmonic_suffix n) hb)) (hR π).le
  rw [hpl, hpl, ← mul_div_assoc, div_le_div_iff₀ (hR π) (hR τ)]
  calc
    _ ≤ N * (Real.exp (B * (1 + Real.log n)) * R π) := mul_le_mul_of_nonneg_left hprod hN
    _ = _ := by ring

private theorem permLaw_atom (n : ℕ) (arr : Arrangement) (d : ℝ) (π : Perm (Fin n)) :
    chance (permLaw n arr d) {π} = plMass (rate arr d) π.symm := by
  classical
  have h : 0 ≤ plMass (rate arr d) π.symm := by
    unfold plMass
    exact Finset.prod_nonneg fun _ _ =>
      div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  simp [chance, measureReal_def, permLaw, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply', Set.indicator, h, eq_comm]

theorem corner_from_final : Statements.lem_final → Statements.prop_corner := by
  classical
  intro hFinal n m d arr _ hm hd
  change ∀ σ : Perm (Fin n), _
  intro σ hσ
  let G := cornerObserve arr m σ
  let μ := permLaw n arr d
  let S := completions G
  have he : {π : Perm (Fin n) | cornerObserve arr m π = G} = S :=
    Set.ext fun π => (corner_completion arr σ π).symm
  have hσ' : 0 < chance μ S := by
    change 0 < chance μ {π | cornerObserve arr m π = G} at hσ
    rwa [he] at hσ
  have h₀ : μ S ≠ 0 := fun h => ne_of_gt hσ' ((measureReal_eq_zero_iff (measure_ne_top μ S)).mpr h)
  have hcond : IsProbabilityMeasure (cond μ S) :=
    ProbabilityTheory.cond_isProbabilityMeasure h₀
  have hs : SupportedBy (cond μ S) S := by
    rw [SupportedBy, ae_iff]
    change cond μ S Sᶜ = 0
    rw [cond_apply MeasurableSet.of_discrete, Set.inter_compl_self, measure_empty, mul_zero]
  have hG : σ ∈ completions G := (corner_completion arr σ σ).mpr rfl
  have hCard : Set.ncard {i | FreeLabel G i} = Set.ncard {j | FreeSlot G j} := by
    apply Set.BijOn.ncard_eq (f := σ)
    refine ⟨fun i hi => Tier2.image_freeSlot hG hi, σ.injective.injOn, ?_⟩
    intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    change G.edge (σ.symm j) = none
    cases hEdge : G.edge (σ.symm j) with
    | none => rfl
    | some j' =>
      have hEq : j = j' := (σ.apply_symm_apply j).symm.trans (hG _ _ hEdge)
      exact (hj (σ.symm j) (hEq.symm ▸ hEdge)).elim
  have hatom (π : Perm (Fin n)) (hπ : π ∈ S) :
      chance (cond μ S) {π} = chance μ {π} / chance μ S := by
    rw [chance, measureReal_def, cond_apply MeasurableSet.of_discrete,
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hπ),
      ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
    exact mul_comm _ _
  have htv := (hFinal n _ G (cond μ S) hcond hs rfl hCard.symm).1
    ((m : ℝ) * (Real.exp (d * m) - 1) * (1 + Real.log n)) ?_
  · change finiteTV (cond μ {π | cornerObserve arr m π = G}) (uniformCompletion G) ≤ _
    rw [he]
    simpa only [neg_mul] using htv
  · intro π hπ τ hτ
    rw [RatioBound, hatom π hπ, hatom τ hτ, ← mul_div_assoc, ← mul_div_assoc]
    constructor
    · apply div_le_div_of_nonneg_right _ hσ'.le
      rw [permLaw_atom, permLaw_atom]
      exact corner_mass_bound hm hd.1.le arr σ π τ hπ hτ
    · apply div_le_div_of_nonneg_right _ hσ'.le
      rw [permLaw_atom, permLaw_atom]
      exact corner_mass_bound hm hd.1.le arr σ τ π hτ hπ

end LuceCycles.Tier3
