-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier2.Explore

open Equiv Equiv.Perm Relation MeasureTheory Set
open scoped BigOperators

namespace LuceCycles.Tier2

variable {n : ℕ} {G P : PartialGraph n} {π : Perm (Fin n)}

theorem open_of_freeSlot {a : Fin n} (ha : FreeSlot G a) : ¬ ClosedComponent G a := by
  rintro ⟨y, hy, hyr⟩
  rcases hyr.cases_tail with h | ⟨i, _, hi⟩
  · subst y
    exact ha a hy
  · exact ha i hi

theorem reaches_of_terminal_path {a h t : Fin n} (hGP : GraphExtends G P)
    (hah : Reaches G a h) (hh : FreeLabel P h) (hat : Reaches P a t) : Reaches G a t := by
  induction hah using ReflTransGen.head_induction_on with
  | refl =>
    have := freeLabel_reaches_eq hh hat
    subst t
    exact .refl
  | @head a c hac _ ih =>
    rcases hat.cases_head with h | ⟨j, haj, hjt⟩
    · subst t
      exact .refl
    · have : c = j := edge_right_unique P (hGP a c hac) haj
      subst j
      exact (ih hjt).head hac

theorem reaches_before {a s t : Fin n} (hGP : GraphExtends G P) (hπ : π ∈ completions P)
    (hat : Reaches G a t) (hst : Reaches P s t) :
    Reaches P s a ∨ Reaches G a s := by
  induction hat with
  | refl => exact Or.inl hst
  | @tail u t hau hut ih =>
    rcases hst.cases_tail with h | ⟨v, hsv, hvt⟩
    · subst t
      exact Or.inr (hau.tail hut)
    · have : u = v := edge_left_unique hπ (hGP u t hut) hvt
      subst v
      exact ih hsv

theorem positive_path_to_tail {a b s t : Fin n} (hGP : GraphExtends G P)
    (hπ : π ∈ completions P) (has : Reaches G a s) (hbt : Reaches G b t)
    (hd : ¬ SameComponent G s t) (hst : Reaches P s t) :
    ∃ y, P.edge a = some y ∧ Reaches P y b := by
  have hab : a ≠ b := by
    rintro rfl
    exact hd (reaches_compare_end has hbt)
  rcases reaches_before hGP hπ hbt hst with hsb | hbs
  · exact ((reaches_mono hGP has).trans hsb).cases_head.resolve_left hab
  · exact (hd (reaches_compare_end hbs hbt)).elim

theorem positive_path_to_own_tail {a s : Fin n} (hGP : GraphExtends G P)
    (hπ : π ∈ completions P) (has : Reaches G a s) (hs : ClosedComponent P s) :
    ∃ y, P.edge a = some y ∧ Reaches P y a :=
  closed_of_reaches_closed hπ (reaches_mono hGP has) hs

theorem positive_path_hits {a b : Fin n} {B : Finset (Fin n)}
    (h : ∃ y, P.edge a = some y ∧ Reaches P y b)
    (hB : ∀ i j, j ∈ B → P.edge i = some j → Reaches P j b → j = b) :
    ∃ r, hitsWithin P (insert b B) {b} r a := by
  obtain ⟨y, hy, hyb⟩ := h
  refine hits_of_edge_reaches hy hyb (Finset.mem_singleton_self _) ?_
  intro i j hj hij hjb
  rcases Finset.mem_insert.1 hj with h | hj
  · exact h
  · exact hB i j hj hij hjb

theorem hitsWithin_mono_graph {a : Fin n} {A B : Finset (Fin n)} {r : ℕ}
    (hGP : GraphExtends G P) (h : hitsWithin G A B r a) : hitsWithin P A B r a := by
  induction r generalizing a with
  | zero => exact h.elim
  | succ r ih =>
    obtain ⟨y, hy, hyB | ⟨hyA, hrec⟩⟩ := h
    · exact ⟨y, hGP _ _ hy, Or.inl hyB⟩
    · exact ⟨y, hGP _ _ hy, Or.inr ⟨hyA, ih hrec⟩⟩

noncomputable def freeRows (G : PartialGraph n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (FreeLabel G)

noncomputable def freeSlots (G : PartialGraph n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (FreeSlot G)

@[simp] theorem mem_freeRows {i : Fin n} : i ∈ freeRows G ↔ FreeLabel G i := by
  classical
  simp [freeRows]

@[simp] theorem mem_freeSlots {i : Fin n} : i ∈ freeSlots G ↔ FreeSlot G i := by
  classical
  simp [freeSlots]

theorem coe_freeRows : (freeRows G : Set (Fin n)) = {i | FreeLabel G i} :=
  Set.ext fun _ => mem_freeRows

theorem coe_freeSlots : (freeSlots G : Set (Fin n)) = {j | FreeSlot G j} :=
  Set.ext fun _ => mem_freeSlots

theorem blockSupport_all_free :
    blockSupport G (freeRows G) (freeSlots G) = completions G := by
  ext π
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  ext j
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact mem_freeSlots.2 (image_freeSlot h (mem_freeRows.1 hi))
  · intro hj
    refine ⟨π.symm j, mem_freeRows.2 ?_, π.apply_symm_apply j⟩
    cases he : G.edge (π.symm j) with
    | none => exact he
    | some l =>
      have hjl : j = l := by simpa using h _ _ he
      subst l
      exact ((mem_freeSlots.1 hj) _ he).elim

theorem fullBlock_edge (hπ : π ∈ completions G) (i : Fin n) :
    (finishBlock G (freeRows G) (freeSlots G) π).edge i = some (π i) := by
  cases he : G.edge i with
  | none => exact block_edge (by rwa [blockSupport_all_free]) (mem_freeRows.2 he)
  | some j => exact extendGraph_edge.2 (Or.inl (by rwa [hπ i j he]))

theorem fullBlock_closed (hπ : π ∈ completions G) (i : Fin n) :
    ClosedComponent (finishBlock G (freeRows G) (freeSlots G) π) i := by
  by_contra h
  obtain ⟨j, _, hj⟩ := exists_head (extendGraph_completion hπ _) h
  change (finishBlock G (freeRows G) (freeSlots G) π).edge j = none at hj
  rw [fullBlock_edge hπ] at hj
  cases hj

theorem extends_fullBlock (hπ : π ∈ completions G) (hP : π ∈ completions P) :
    GraphExtends P (finishBlock G (freeRows G) (freeSlots G) π) :=
  fun i j h => (fullBlock_edge hπ i).trans (congrArg some (hP i j h))

theorem switch_nonneg_of_row {μ : Measure (Perm (Fin n))} [IsProbabilityMeasure μ]
    {rows slots : Finset (Fin n)} {K : ℝ}
    (hr : rows.Nonempty) (hrows : ∀ i ∈ rows, FreeLabel G i)
    (hslots : ∀ j ∈ slots, FreeSlot G j)
    (hS : SupportedBy μ (blockSupport G rows slots)) (hSw : SwitchBound μ G rows slots K) :
    0 ≤ K := by
  classical
  obtain ⟨i, hi⟩ := hr
  have hsum : (∑ j ∈ slots, chance μ {π | π i = j}) = 1 := by
    rw [← chance_partition hS (E := Set.univ) slots (fun j => {π | π i = j})]
    · simp [chance]
    · exact fun j _ l _ h => Set.disjoint_left.2 fun π hj hl => h (hj.symm.trans hl)
    · exact fun π hp => ⟨fun _ => ⟨π i, block_image hp hi, rfl⟩, fun _ => Set.mem_univ _⟩
  have hex : ∃ j ∈ slots, 0 < chance μ {π | π i = j} := by
    by_contra! h
    have := Finset.sum_nonpos h
    linarith
  obtain ⟨j, hj, hp⟩ := hex
  have h := switch_slots_mass (H := emptyGraph n) hSw (by simp [InsideBlock, emptyGraph])
    hi (hrows i hi) rfl hj (hslots j hj) (by simp [FreeSlot, emptyGraph])
    hj (hslots j hj) (by simp [FreeSlot, emptyGraph])
  simp only [completions_emptyGraph, Set.univ_inter] at h
  apply zero_le_one.trans ((mul_le_mul_iff_right₀ hp).1 ?_)
  simpa only [mul_one, mul_comm (chance μ {π | π i = j}) K] using h

theorem firstHit_bound {μ : Measure (Perm (Fin n))} [IsProbabilityMeasure μ]
    {rows slots : Finset (Fin n)} {K : ℝ} (hK : 0 ≤ K)
    (hrows : ∀ i ∈ rows, FreeLabel G i) (hslots : ∀ j ∈ slots, FreeSlot G j)
    (hS : SupportedBy μ (blockSupport G rows slots)) (hSw : SwitchBound μ G rows slots K)
    {a b : Fin n} {B : Finset (Fin n)} (hB : B.Nonempty) (hstop : insert b B ⊆ slots) :
    chance μ (firstHitEvent (finishBlock G rows slots) (insert b B) {b} a) ≤ K / B.card :=
  (firstHit_le_competitors hK hrows hslots hS hSw b B hB hstop a).trans
    (mul_le_of_le_one_right (div_nonneg hK (Nat.cast_nonneg _)) (by
      have hle := measureReal_mono (μ := μ)
        (Set.subset_univ (firstHitEvent (finishBlock G rows slots) (insert b B) B a))
      rw [probReal_univ] at hle
      exact hle))

end LuceCycles.Tier2
