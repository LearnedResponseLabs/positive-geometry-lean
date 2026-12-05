-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory Set
open scoped BigOperators

namespace LuceCycles.TwoPaths.Exposure

section PrefixMass

variable {Ω α : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

omit [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] in
private theorem node_eq_of_mem {ans : ℕ → Ω → α} {t : ℕ} {x y : Ω}
    (h : y ∈ prefixNode ans t x) : prefixNode ans t y = prefixNode ans t x := by
  ext z
  change (∀ u < t, ans u z = ans u y) ↔ (∀ u < t, ans u z = ans u x)
  exact ⟨fun hz u hu => (hz u hu).trans (h u hu),
    fun hz u hu => (hz u hu).trans (h u hu).symm⟩

omit [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] in
private theorem mem_own_node (ans : ℕ → Ω → α) (t : ℕ) (x : Ω) :
    x ∈ prefixNode ans t x := fun _ _ => rfl

omit [Fintype Ω] in
private theorem chance_sum_nodes (ans : ℕ → Ω → α) (t : ℕ) (E : Set Ω)
    [Fintype (range (prefixNode ans t))] :
    chance μ E = ∑ C : range (prefixNode ans t), chance μ (E ∩ C.val) := by
  have hu : (⋃ C : range (prefixNode ans t), E ∩ C.val) = E := by
    ext x
    constructor
    · intro hx
      obtain ⟨C, hxC⟩ := mem_iUnion.mp hx
      exact hxC.1
    · intro hx
      exact mem_iUnion.mpr ⟨⟨prefixNode ans t x, mem_range_self x⟩, hx, mem_own_node ans t x⟩
  change μ.real E = ∑ C : range (prefixNode ans t), μ.real (E ∩ C.val)
  nth_rw 1 [← hu]
  apply measureReal_iUnion_fintype _ (fun _ => MeasurableSet.of_discrete)
  intro C D hCD
  refine disjoint_left.mpr fun x hxC hxD => hCD (Subtype.ext ?_)
  obtain ⟨y, hy⟩ := C.property
  obtain ⟨z, hz⟩ := D.property
  have hc : x ∈ prefixNode ans t y := hy.symm ▸ hxC.2
  have hd : x ∈ prefixNode ans t z := hz.symm ▸ hxD.2
  exact hy.symm.trans ((node_eq_of_mem hc).symm.trans ((node_eq_of_mem hd).trans hz))

private theorem compare_on_nodes (ans : ℕ → Ω → α) (t : ℕ) {S T : Set Ω}
    (hTS : T ⊆ S) (a b : ℝ)
    (h : ∀ x ∈ S, a * chance μ (S ∩ prefixNode ans t x) ≤
      b * chance μ (T ∩ prefixNode ans t x)) :
    a * chance μ S ≤ b * chance μ T := by
  classical
  letI := (finite_range (prefixNode ans t)).fintype
  rw [chance_sum_nodes μ ans t S, chance_sum_nodes μ ans t T, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro C _
  by_cases hx : (S ∩ C.val).Nonempty
  · obtain ⟨x, hxS, hxC⟩ := hx
    obtain ⟨y, hy⟩ := C.property
    have eq : prefixNode ans t x = C.val :=
      (node_eq_of_mem (show x ∈ prefixNode ans t y from hy.symm ▸ hxC)).trans hy
    simpa only [eq] using h x hxS
  · have hS : S ∩ C.val = ∅ := not_nonempty_iff_eq_empty.mp hx
    have hT : T ∩ C.val = ∅ :=
      eq_empty_of_subset_empty (hS ▸ inter_subset_inter_left _ hTS)
    simp [hS, hT, chance]

omit [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] in
private theorem restrict_node {ans : ℕ → Ω → α} {t : ℕ} {x : Ω}
    {root E : Set Ω} (hE : PrefixObservable ans t E) (hx : x ∈ E) :
    (root ∩ E) ∩ prefixNode ans t x = root ∩ prefixNode ans t x := by
  ext y
  exact ⟨fun hy => ⟨hy.1.1, hy.2⟩,
    fun hy => ⟨⟨hy.1, (hE x y hy.2).mpr hx⟩, hy.2⟩⟩

omit [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] in
private theorem retained_succ {start t : ℕ} (h : start ≤ t) (stopped allowed : ℕ → Set Ω) :
    Retained stopped allowed start (t + 1) =
      Retained stopped allowed start t ∩ (stopped t ∪ allowed t) := by
  ext x
  constructor
  · intro hx
    exact ⟨fun u hu hut => hx u hu (by omega), hx t h (by omega)⟩
  · intro hx u hu hut
    rcases Nat.lt_or_ge u t with hlt | hge
    · exact hx.1 u hu hlt
    · have eq : u = t := by omega
      exact eq.symm ▸ hx.2

omit [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] in
private theorem retained_observable (ans : ℕ → Ω → α) (stopped allowed : ℕ → Set Ω)
    (hs : ∀ u, PrefixObservable ans u (stopped u))
    (ha : ∀ u, PrefixObservable ans (u + 1) (allowed u)) (start t : ℕ) :
    PrefixObservable ans t (Retained stopped allowed start t) := by
  intro x y hy
  have same u (hu : u < t) :
      (y ∈ stopped u ∨ y ∈ allowed u) ↔ (x ∈ stopped u ∨ x ∈ allowed u) :=
    or_congr (hs u x y (fun v hv => hy v (by omega)))
      (ha u x y (fun v hv => hy v (by omega)))
  exact ⟨fun h u hu hut => (same u hut).mp (h u hu hut),
    fun h u hu hut => (same u hut).mpr (h u hu hut)⟩

/-- Retaining answers and padding stopped histories gives the product bound of Step 6. -/
theorem padded_mass : PaddedLowerBound := by
  intro Ω α _ _ _ μ _ ans root stopped allowed a start finish hsf _ hs ha hfactor hlocal hend
  let livePrefix := fun t => root ∩ Retained stopped allowed start t
  have hstep (t : ℕ) (hst : start ≤ t) (htf : t < finish) :
      a t * chance μ (livePrefix t) ≤ chance μ (livePrefix (t + 1)) := by
    have hsub : livePrefix (t + 1) ⊆ livePrefix t := by
      intro x hx
      exact ⟨hx.1, fun u hu hut => hx.2 u hu (by omega)⟩
    suffices h : a t * chance μ (livePrefix t) ≤ 1 * chance μ (livePrefix (t + 1)) by
      simpa only [one_mul] using h
    apply compare_on_nodes μ ans t hsub
    intro x hx
    rw [one_mul, show livePrefix t ∩ prefixNode ans t x = root ∩ prefixNode ans t x from
      restrict_node (retained_observable ans stopped allowed hs ha start t) hx.2]
    by_cases hstop : x ∈ stopped t
    · calc
        _ ≤ chance μ (root ∩ prefixNode ans t x) :=
          mul_le_of_le_one_left measureReal_nonneg (hfactor t hst htf).2
        _ ≤ _ := by
          apply measureReal_mono (h₂ := measure_ne_top _ _)
          intro y (hy : y ∈ root ∩ prefixNode ans t x)
          refine ⟨⟨hy.1, ?_⟩, hy.2⟩
          rw [retained_succ hst]
          exact ⟨(retained_observable ans stopped allowed hs ha start t x y hy.2).mpr hx.2,
            Or.inl ((hs t x y hy.2).mpr hstop)⟩
    · exact (hlocal t hst htf x hx hstop).trans (measureReal_mono fun y hy =>
        ⟨⟨hy.1.1, by
          rw [retained_succ hst]
          exact ⟨(retained_observable ans stopped allowed hs ha start t x y hy.1.2).mpr hx.2,
            Or.inr hy.2⟩⟩, hy.1.2⟩)
  have step_product (t : ℕ) (hst : start ≤ t) (htf : t ≤ finish) :
      (∏ u ∈ Finset.Ico start t, a u) * chance μ root ≤ chance μ (livePrefix t) := by
    induction t, hst using Nat.le_induction with
    | base =>
        have eq : livePrefix start = root := by
          ext x
          exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun _ hu hlt => (Nat.not_lt_of_ge hu hlt).elim⟩⟩
        simp [eq]
    | succ t hst ih =>
        rw [Finset.prod_Ico_succ_top hst, mul_comm (∏ u ∈ Finset.Ico start t, a u), mul_assoc]
        exact (mul_le_mul_of_nonneg_left (ih (by omega)) (hfactor t hst (by omega)).1).trans
          (hstep t hst (by omega))
  exact (step_product finish hsf le_rfl).trans (measureReal_mono fun x hx => ⟨hx.1, hend hx⟩)

/-- Successive survival estimates multiply over intervals in chronological order. -/
theorem chained_mass : ConditionalChain := by
  intro Ω α _ _ _ μ _ ans root surviving intervals finish δ hδ hanti hobs hpair hends hlocal
  let E := fun t => root ∩ surviving t
  have hE : Antitone E := fun _ _ hab => inter_subset_inter_right _ (hanti hab)
  let r := 1 - δ
  have hr : 0 ≤ r := sub_nonneg.mpr hδ.2
  have step (I : ℕ × ℕ) (hI : I ∈ intervals) :
      chance μ (E I.2) ≤ r * chance μ (E I.1) := by
    suffices h : 1 * chance μ (E I.2) ≤ r * chance μ (E I.1) by
      simpa only [one_mul] using h
    have hsub := hE (hends I hI).1
    have chain := compare_on_nodes μ ans I.1 hsub (-r) (-1)
    have hb : (-r) * chance μ (E I.1) ≤ (-1) * chance μ (E I.2) := by
      apply chain
      intro x hx
      have hs : E I.1 ∩ prefixNode ans I.1 x = root ∩ prefixNode ans I.1 x :=
        restrict_node (hobs I.1) hx.2
      rw [hs, show E I.2 ∩ prefixNode ans I.1 x =
        (root ∩ prefixNode ans I.1 x) ∩ surviving I.2 by
          simp only [E, inter_assoc, inter_comm (surviving I.2)]]
      linarith [hlocal I hI x hx]
    linarith
  have chain_from (is : List (ℕ × ℕ)) (lo : ℕ)
      (hp : is.Pairwise fun a b => a.2 ≤ b.1)
      (hrange : ∀ I ∈ is, lo ≤ I.1 ∧ I.2 ≤ finish)
      (hsteps : ∀ I ∈ is, chance μ (E I.2) ≤ r * chance μ (E I.1))
      (hlo : lo ≤ finish) :
      chance μ (E finish) ≤ r ^ is.length * chance μ (E lo) := by
    induction is generalizing lo with
    | nil => simpa [chance] using (measureReal_mono (μ := μ) (hE hlo))
    | cons I is ih =>
        rw [List.pairwise_cons] at hp
        have hb := hrange I (List.mem_cons_self ..)
        have hs := hsteps I (List.mem_cons_self ..)
        have rest := ih I.2 hp.2
          (fun J hJ => ⟨hp.1 J hJ, (hrange J (List.mem_cons_of_mem _ hJ)).2⟩)
          (fun J hJ => hsteps J (List.mem_cons_of_mem _ hJ)) hb.2
        have hc : chance μ (E I.1) ≤ chance μ (E lo) := measureReal_mono (hE hb.1)
        calc
          _ ≤ r ^ is.length * chance μ (E I.2) := rest
          _ ≤ r ^ is.length * (r * chance μ (E lo)) :=
            mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hc hr)) (pow_nonneg hr _)
          _ = _ := by rw [List.length_cons, pow_succ, mul_assoc]
  exact (chain_from intervals 0 hpair (fun I hI => ⟨Nat.zero_le _, (hends I hI).2⟩) step
    (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_left
    (measureReal_mono inter_subset_left) (pow_nonneg hr _))

/-- Sum the pre-query bounds over all opportunities, including terminal answers. -/
theorem summed_opportunities : OpportunitySum := by
  intro Ω α _ _ _ μ _ ans L J m a hL
  constructor <;> intro h
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    rw [Finset.mem_range] at ht
    have hs (x : Ω) (hx : x ∈ L t) : L t ∩ prefixNode ans t x = prefixNode ans t x := by
      simpa using restrict_node (root := univ) (hL t ht) hx
    simpa only [one_mul] using compare_on_nodes μ ans t
      (inter_subset_left : L t ∩ J t ⊆ L t) a 1 (fun x hx => by
        rw [one_mul, hs x hx, inter_assoc, inter_comm (J t), ← inter_assoc, hs x hx]
        exact h t ht x hx)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    rw [Finset.mem_range] at ht
    have hs (x : Ω) (hx : x ∈ L t) : L t ∩ prefixNode ans t x = prefixNode ans t x := by
      simpa using restrict_node (root := univ) (hL t ht) hx
    have hb := compare_on_nodes μ ans t (inter_subset_left : L t ∩ J t ⊆ L t)
      (-a) (-1) (fun x hx => by
        rw [hs x hx, inter_assoc, inter_comm (J t), ← inter_assoc, hs x hx]
        linarith [h t ht x hx])
    linarith

end PrefixMass

/-- The first-stop decomposition in Step 2 charges one half on each switch node. -/
theorem partition_mass : FirstStopPartition := by
  intro Ω ι _ _ _ _ μ _ same closed fail merger survives sw hd hw hcover
  have hs : same ⊆ fail ∪ merger ∪ survives ∪ ⋃ i, sw i ∩ same := by
    intro x hx
    rcases hcover hx with h | h
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i, hi, hx⟩)
  have hsw : (⋃ i, sw i) ⊆ closedᶜ := iUnion_subset fun i => (hw i).1
  have hmass : chance μ (⋃ i, sw i ∩ same) ≤ (1 / 2 : ℝ) * (1 - chance μ closed) := by
    calc
      _ ≤ ∑ i, chance μ (sw i ∩ same) := measureReal_iUnion_fintype_le _
      _ = (1 / 2 : ℝ) * ∑ i, chance μ (sw i) := by
        simp only [fun i => (hw i).2, Finset.mul_sum]
      _ = (1 / 2 : ℝ) * chance μ (⋃ i, sw i) := by
        rw [chance, measureReal_iUnion_fintype hd (fun _ => MeasurableSet.of_discrete)]
        rfl
      _ ≤ _ := by
        have hb : chance μ (⋃ i, sw i) ≤ 1 - chance μ closed :=
          (measureReal_mono hsw).trans_eq (probReal_compl_eq_one_sub MeasurableSet.of_discrete)
        linarith
  have h₁ : chance μ same ≤ chance μ (fail ∪ merger ∪ survives ∪ ⋃ i, sw i ∩ same) :=
    measureReal_mono hs
  have h₂ := measureReal_union_le (μ := μ) (fail ∪ merger ∪ survives) (⋃ i, sw i ∩ same)
  have h₃ := measureReal_union_le (μ := μ) (fail ∪ merger) survives
  have h₄ := measureReal_union_le (μ := μ) fail merger
  change chance μ (fail ∪ merger ∪ survives ∪ ⋃ i, sw i ∩ same) ≤ _ at h₂
  change chance μ (fail ∪ merger ∪ survives) ≤ _ at h₃
  change chance μ (fail ∪ merger) ≤ _ at h₄
  simp only [chance] at h₁ h₂ h₃ h₄ hmass ⊢
  linarith

end LuceCycles.TwoPaths.Exposure
