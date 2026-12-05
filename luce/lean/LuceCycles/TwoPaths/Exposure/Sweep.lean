-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets

namespace LuceCycles.TwoPaths.Exposure

/-- The primary sweep descends in rank. Each primary answer precedes its batch. -/
def queryPrecedes {n : ℕ} (a b : WindowQuery n) : Prop :=
  index b.1 < index a.1 ∨ a.1 = b.1 ∧
    match a.2, b.2 with
    | none, some _ => True
    | some i, some j => i < j
    | _, _ => False

private theorem queryPrecedes_asymm {n : ℕ} {a b : WindowQuery n} :
    queryPrecedes a b → ¬ queryPrecedes b a := by
  rintro (h | ⟨he, h⟩) (h' | ⟨he', h'⟩)
  · exact (Nat.lt_asymm h h')
  · rw [he'] at h
    exact (Nat.lt_irrefl _ h)
  · rw [he] at h'
    exact (Nat.lt_irrefl _ h')
  · rcases a with ⟨j, o⟩
    rcases b with ⟨k, p⟩
    rcases o with _ | i <;> rcases p with _ | u <;> try contradiction
    exact (lt_asymm h h')

theorem window_range_bounds {n : ℕ} {W : WindowData n} {s₁ : ℕ}
    (h : WindowRange W s₁) :
    W.R + W.N ≤ W.s₂ ∧ W.s₂ + W.R ≤ n ∧
    (W.arr = .fastLast → n - n / 2 ≤ W.s₂ - W.R - W.N) := by
  obtain ⟨_, _, _, _, _, hrange⟩ := h
  have hlo := hrange ((W.s₂ : ℤ) - W.R - W.N) (by omega) (by omega)
  have hhi := hrange ((W.s₂ : ℤ) + W.R) (by omega) (by omega)
  cases ha : W.arr <;> simp [SupplyRange, ha] at hlo hhi ⊢ <;> omega

theorem window_sub_add {n : ℕ} {W : WindowData n} {s₁ : ℕ}
    (h : WindowRange W s₁) :
    W.s₂ - W.R - W.N + (W.N + 2 * W.R) = W.s₂ + W.R := by
  have := (window_range_bounds h).1
  omega

theorem index_le_size {n : ℕ} (j : Fin n) : index j ≤ n := by
  have := j.isLt
  simp only [index]
  omega

private theorem mem_short_window {n : ℕ} (W : WindowData n) (q : WindowQuery n) :
    q ∈ windowQueries W ↔
      (index q.1 ≤ W.s₂ + W.R ∧ W.s₂ + W.R < index q.1 + (W.N + 2 * W.R)) ∧
      match q.2 with
      | none => True
      | some i => W.arr = .fastLast ∧ W.rows i = 1 ∧ W.b i = n + 1 - index q.1 := by
  classical
  rcases q with ⟨j, o⟩
  cases ha : W.arr <;> cases o <;>
    simp [windowQueries, shortWindowQueries, List.mem_flatMap, ha, and_assoc]

theorem mem_window_query {n : ℕ} {W : WindowData n} {s₁ : ℕ} (h : WindowRange W s₁)
    (q : WindowQuery n) :
    q ∈ windowQueries W ↔
      (W.s₂ - W.R - W.N < index q.1 ∧ index q.1 ≤ W.s₂ + W.R) ∧
      match q.2 with
      | none => True
      | some i => W.arr = .fastLast ∧ W.rows i = 1 ∧ W.b i = n + 1 - index q.1 := by
  rw [mem_short_window W q]
  have he := window_sub_add h
  exact and_congr (by omega) Iff.rfl

theorem primary_part_of_query {n : ℕ} {W : WindowData n} {s₁ : ℕ} (h : WindowRange W s₁)
    {q : WindowQuery n} (hq : q ∈ windowQueries W) : windowPart W.arr q.1 = 0 := by
  have hj := ((mem_window_query h q).mp hq).1.1
  cases ha : W.arr
  · rfl
  · have hb := (window_range_bounds h).2.2 ha
    have h₁ : ¬ index q.1 ≤ n - n / 2 := by omega
    have h₂ : ¬ index q.1 ≤ n / 2 := by omega
    simp [windowPart, h₁, h₂]

theorem window_queries_pairwise {n : ℕ} (W : WindowData n) :
    (windowQueries W).Pairwise queryPrecedes := by
  classical
  unfold windowQueries shortWindowQueries
  rw [List.pairwise_flatMap]
  constructor
  · intro j _
    split
    · rw [List.pairwise_cons, List.pairwise_map]
      refine ⟨?_, (List.pairwise_lt_finRange n).sublist (List.filter_sublist) |>.imp ?_⟩
      · intro v hv
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
        exact Or.inr ⟨rfl, trivial⟩
      · intro i i' h
        exact Or.inr ⟨rfl, h⟩
    · simp
  · have sorted : ((List.finRange n).reverse.filter
        (fun j => decide (index j ≤ W.s₂ + W.R ∧ W.s₂ + W.R <
          index j + (W.N + 2 * W.R)))).Pairwise (fun a b => b < a) :=
      (List.pairwise_reverse.mpr (List.pairwise_lt_finRange n)).sublist (List.filter_sublist)
    apply sorted.imp
    intro j k hjk q hq q' hq'
    have hfirst (u : Fin n) (v : WindowQuery n)
        (hv : v ∈ (u, none) :: (if W.arr = .fastLast then
          (List.finRange n).filter (fun i => decide (W.rows i = 1 ∧
            W.b i = n + 1 - index u)) else []).map (fun i => (u, some i))) : v.1 = u := by
      rcases List.mem_cons.mp hv with rfl | h
      · rfl
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        rfl
    have hq₁ := hfirst j q hq
    have hq₂ := hfirst k q' hq'
    apply Or.inl
    rw [hq₁, hq₂]
    exact Nat.succ_lt_succ hjk

theorem mem_prefix_before_query {n : ℕ} (W : WindowData n) (t : Fin (windowQueries W).length)
    (q : WindowQuery n) :
    q ∈ (windowQueries W).take t.val ↔
      q ∈ windowQueries W ∧ queryPrecedes q ((windowQueries W).get t) := by
  have hpair := List.pairwise_iff_getElem.mp (window_queries_pairwise W)
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨List.getElem_mem _, hpair k t.val (by omega) t.isLt (by omega)⟩
  · rintro ⟨hq, hq'⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
    have hkt : k < t.val := by
      rcases lt_trichotomy k t.val with h | h | h
      · exact h
      · subst k
        exact (queryPrecedes_asymm hq' hq').elim
      · exact (queryPrecedes_asymm (hpair t.val k t.isLt hk h) hq').elim
    exact ⟨k, by omega, rfl⟩

private theorem take_filter_of_pairwise {Q : Type*} (p : Q → Bool) (qs : List Q)
    (h : qs.Pairwise (fun a b => p b = true → p a = true)) :
    qs.take (qs.filter p).length = qs.filter p := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      rw [List.pairwise_cons] at h
      cases hp : p q
      · have he : qs.filter p = [] := List.filter_eq_nil_iff.mpr fun b hb => by
          cases hb' : p b
          · simp
          · simpa [hp] using h.1 b hb hb'
        simp [hp, he]
      · simp [hp, ih h.2]

theorem take_cutDepth {n : ℕ} (W : WindowData n) (j : ℕ) :
    (windowQueries W).take (cutDepth (windowQueries W) j) =
      (windowQueries W).filter fun q => decide (j < index q.1) := by
  apply take_filter_of_pairwise
  apply (window_queries_pairwise W).imp
  intro a b hab
  suffices index b.1 ≤ index a.1 by
    simp only [decide_eq_true_eq]
    omega
  rcases hab with h | ⟨h, _⟩
  · exact h.le
  · simp [h]

private theorem cutDepth_le {n : ℕ} (W : WindowData n) (j : ℕ) :
    cutDepth (windowQueries W) j ≤ (windowQueries W).length :=
  List.length_filter_le _ _

private theorem cutDepth_antitone {n : ℕ} (W : WindowData n) :
    Antitone (cutDepth (windowQueries W)) := by
  intro a b hab
  unfold cutDepth
  let qs := windowQueries W
  have eq : (qs.filter (fun q => decide (a < index q.1))).filter
        (fun q => decide (b < index q.1)) = qs.filter (fun q => decide (b < index q.1)) := by
    rw [List.filter_filter]
    congr 1
    funext q
    by_cases h : b < index q.1
    · simp [h, (show a < index q.1 by omega)]
    · simp [h]
  change (qs.filter _).length ≤ (qs.filter _).length
  rw [← eq]
  exact List.filter_sublist.length_le

private theorem cutDepth_lt {n : ℕ} {W : WindowData n} {s₁ : ℕ} (h : WindowRange W s₁)
    {a b : ℕ} (hab : a < b) (ha : W.s₂ - W.R - W.N ≤ a) (hb : b ≤ W.s₂ + W.R) :
    cutDepth (windowQueries W) b < cutDepth (windowQueries W) a := by
  have hs := (window_range_bounds h).2.1
  let j : Fin n := ⟨b - 1, by omega⟩
  have hj : index j = b := by simp [j, index]; omega
  have hmem : (j, none) ∈ windowQueries W :=
    (mem_window_query h _).mpr ⟨by simpa [hj] using And.intro (show W.s₂ - W.R - W.N < b by omega) hb,
      trivial⟩
  apply lt_of_le_of_ne (cutDepth_antitone W hab.le)
  intro he
  have he' := (take_cutDepth W b).symm.trans ((congrArg ((windowQueries W).take) he).trans
    (take_cutDepth W a))
  have ha' : (j, none) ∈ (windowQueries W).filter (fun q => decide (a < index q.1)) :=
    List.mem_filter.mpr ⟨hmem, by simpa [hj] using hab⟩
  have hb' := (List.mem_filter.mp (he'.symm ▸ ha')).2
  simp [hj] at hb'

/-- Good intervals appear in chronological order and include their ending cuts. -/
theorem ordered_good_intervals : GoodIntervalsOrder := by
  intro n W s₁ _ hlen hrange
  classical
  let C := W.s₂ - W.R
  let L := intervalLength W.arr W.w
  let starts := startCuts C W.N L
  let f := fun j => (cutDepth (windowQueries W) j, cutDepth (windowQueries W) (j - L))
  have hN : W.N ≤ C := by
    have := (window_range_bounds hrange).1
    omega
  have hspacing (k : ℕ) (hk : k < W.N / L) :
      (k + 1) * L ≤ W.N := by
    exact (Nat.mul_le_mul_right _ (by omega : k + 1 ≤ W.N / L)).trans (Nat.div_mul_le_self _ _)
  let good := goodCuts W.arr W.b (primaryLength W.w) starts
  change (good.map f).length = good.length ∧
    (good.map f).Pairwise (fun a b => a.2 ≤ b.1) ∧
    ∀ I ∈ good.map f, I.1 < I.2 ∧ I.2 ≤ (windowQueries W).length
  refine ⟨List.length_map f, ?_, ?_⟩
  · rw [List.pairwise_map]
    unfold good goodCuts
    apply List.Pairwise.sublist List.filter_sublist
    unfold starts startCuts
    rw [List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro k l _ hl hkl
    have he := hspacing l (List.mem_range.mp hl)
    have hmul := Nat.mul_le_mul_right L (show k + 1 ≤ l by omega)
    apply cutDepth_antitone W
    change C - l * L ≤ C - k * L - L
    rw [Nat.add_mul, one_mul] at he hmul
    omega
  · intro I hI
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hI
    change j ∈ starts.filter (fun j => decide (GoodStart W.arr W.b (primaryLength W.w) j)) at hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hj).1
    have he := hspacing k (List.mem_range.mp hk)
    rw [Nat.add_mul, one_mul] at he
    change cutDepth (windowQueries W) (C - k * L) <
      cutDepth (windowQueries W) (C - k * L - L) ∧ _
    refine ⟨cutDepth_lt hrange (by omega) (by omega) (by omega), cutDepth_le W _⟩

end LuceCycles.TwoPaths.Exposure
