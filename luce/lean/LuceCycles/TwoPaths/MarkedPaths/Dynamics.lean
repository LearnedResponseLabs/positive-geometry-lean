-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets
import LuceCycles.Tier2.MatchingEvents
import LuceCycles.Tier2.Switch

open Equiv Equiv.Perm Relation ProbabilityTheory
open LuceCycles.Tier2

namespace LuceCycles.TwoPaths.MarkedPaths

variable {n : ℕ} {G H : PartialGraph n} {σ : Perm (Fin n)} {v u i r h l : Fin n}

theorem head_spec (hh : openHead G v = some h) :
    FreeLabel G h ∧ Reaches G v h := by
  classical
  simpa only [decide_eq_true_eq] using List.find?_some hh

theorem tail_spec (hl : openTail G v = some l) :
    FreeSlot G l ∧ Reaches G l v := by
  classical
  simpa only [decide_eq_true_eq] using List.find?_some hl

theorem head_eq_of_reaches (hh : FreeLabel G h) (hv : Reaches G v h) :
    openHead G v = some h := by
  classical
  cases e : openHead G v with
  | none =>
    have hn := List.find?_eq_none.mp e h (List.mem_finRange h)
    exact (hn (decide_eq_true ⟨hh, hv⟩)).elim
  | some x =>
    obtain ⟨hx, hvx⟩ := head_spec e
    rcases reaches_compare_end hvx hv with hxh | hhx
    · rw [freeLabel_reaches_eq hx hxh]
    · rw [freeLabel_reaches_eq hh hhx]

theorem reaches_compare_start (hc : σ ∈ completions G)
    (ha : Reaches G u v) (hb : Reaches G h v) : SameComponent G u h := by
  have reverse (a b : Fin n) (p : Reaches G a b) :
      ReflTransGen (fun x y => G.edge y = some x) b a := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.head e
  have unique : Relator.RightUnique (fun x y => G.edge y = some x) :=
    fun _ _ _ ha hb => edge_left_unique hc ha hb
  rcases ReflTransGen.total_of_right_unique unique (reverse _ _ ha) (reverse _ _ hb) with p | p
  · exact Or.inr (reaches_of_reverse p)
  · exact Or.inl (reaches_of_reverse p)

theorem tail_eq_of_reaches (hc : σ ∈ completions G) (hl : FreeSlot G l) (hv : Reaches G l v) :
    openTail G v = some l := by
  classical
  cases e : openTail G v with
  | none =>
    have hn := List.find?_eq_none.mp e l (List.mem_finRange l)
    exact (hn (decide_eq_true ⟨hl, hv⟩)).elim
  | some x =>
    obtain ⟨hx, hxv⟩ := tail_spec e
    rcases reaches_compare_start hc hxv hv with hxl | hlx
    · rw [freeSlot_reaches_eq hl hxl]
    · rw [freeSlot_reaches_eq hx hlx]

theorem heads_of_open (hc : σ ∈ completions G) (hv : ¬ ClosedComponent G v) :
    ∃ h, openHead G v = some h := by
  obtain ⟨h, hr, hf⟩ := exists_head hc hv
  exact ⟨h, head_eq_of_reaches hf hr⟩

theorem tails_of_open (hc : σ ∈ completions G) (hv : ¬ ClosedComponent G v) :
    ∃ l, openTail G v = some l := by
  obtain ⟨l, hr, hf⟩ := exists_tail hc hv
  exact ⟨l, tail_eq_of_reaches hc hf hr⟩

private theorem return_of_closed_reaches (hclosed : ClosedComponent G v) :
    ∀ x, Reaches G v x → Reaches G x v := by
  obtain ⟨next, he, hn⟩ := hclosed
  intro x hx
  induction hx with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    rcases ih.cases_head with e | ⟨c, hac, hcv⟩
    · subst a
      rw [edge_right_unique G he hab] at hn
      exact hn
    · rw [edge_right_unique G hac hab] at hcv
      exact hcv

theorem open_of_reaches_free (hr : Reaches G v h)
    (hf : FreeLabel G h) : ¬ ClosedComponent G v := by
  intro hclosed
  have e := freeLabel_reaches_eq hf (return_of_closed_reaches hclosed _ hr)
  subst h
  obtain ⟨x, hx, _⟩ := hclosed
  rw [hf] at hx
  cases hx

theorem open_of_free_reaches (hc : σ ∈ completions G) (hr : Reaches G l v)
    (hf : FreeSlot G l) : ¬ ClosedComponent G v :=
  fun hclosed => open_of_freeSlot hf (closed_of_reaches_closed hc hr hclosed)

theorem step_edge_iff (hir : σ i = r) (hi : FreeLabel G i) :
    (extendGraph G σ (fun x _ => x = i)).edge u = some v ↔
      G.edge u = some v ∨ u = i ∧ v = r := by
  rw [extendGraph_edge]
  constructor
  · rintro (e | ⟨_, rfl, e⟩)
    · exact Or.inl e
    · exact Or.inr ⟨rfl, e.symm.trans hir⟩
  · rintro (e | ⟨rfl, rfl⟩)
    · exact Or.inl e
    · exact Or.inr ⟨hi, rfl, hir⟩

theorem step_label_free (hir : σ i = r) (hi : FreeLabel G i)
    (hh : FreeLabel G h) (hne : i ≠ h) : FreeLabel (extendGraph G σ (fun x _ => x = i)) h := by
  change (extendGraph G σ (fun x _ => x = i)).edge h = none
  cases e : (extendGraph G σ (fun x _ => x = i)).edge h with
  | none => rfl
  | some a =>
    rcases (step_edge_iff hir hi).1 e with he | ⟨he, _⟩
    · rw [hh] at he
      cases he
    · exact (hne he.symm).elim

theorem step_slot_free (hir : σ i = r) (hi : FreeLabel G i)
    (hl : FreeSlot G l) (hne : r ≠ l) : FreeSlot (extendGraph G σ (fun x _ => x = i)) l := by
  intro a ha
  exact ((step_edge_iff hir hi).1 ha).elim (hl a) (fun e => hne e.2.symm)

/-- The two endpoints move only when their free row or free rank is used (9.8c, 3397–3414). -/
theorem endpoint_update : HeadTailUpdate := by
  intro n G σ i r v h l hc hir hi hr hh hl H
  have ext : GraphExtends G H := extendGraph_extends _
  have hc' : σ ∈ completions H := extendGraph_completion hc _
  have edge : H.edge i = some r := (step_edge_iff hir hi).2 (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨hf, hvh⟩ := head_spec hh
  obtain ⟨lf, hlv⟩ := tail_spec hl
  have head_stays (hne : i ≠ h) : openHead H v = some h :=
    head_eq_of_reaches (step_label_free hir hi hf hne) (reaches_mono ext hvh)
  have tail_stays (hne : r ≠ l) : openTail H v = some l :=
    tail_eq_of_reaches hc' (step_slot_free hir hi lf hne) (reaches_mono ext hlv)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun hi' hr' => ⟨head_stays hi', tail_stays hr'⟩⟩
  · intro closed
    constructor
    · by_contra hne
      obtain ⟨hf', hr'⟩ := head_spec (head_stays hne)
      exact open_of_reaches_free hr' hf' closed
    · by_contra hne
      obtain ⟨hf', hr'⟩ := tail_spec (tail_stays hne)
      exact open_of_free_reaches hc' hr' hf' closed
  · rintro ⟨e₁, e₂⟩
    have he : H.edge h = some l := by simpa only [e₁, e₂] using edge
    exact closed_of_reaches_closed hc' (reaches_mono ext hvh)
      ⟨l, he, (reaches_mono ext hlv).trans (reaches_mono ext hvh)⟩
  · rintro rfl hrl
    obtain ⟨x, hx⟩ := heads_of_open hc (open_of_freeSlot hr)
    obtain ⟨xf, hrx⟩ := head_spec hx
    have hne : i ≠ x := by
      rintro rfl
      rcases reaches_compare_start hc hrx (hlv.trans hvh) with p | p
      · exact hrl (freeSlot_reaches_eq lf p)
      · exact hrl (freeSlot_reaches_eq hr p).symm
    rw [hx]
    exact ⟨head_eq_of_reaches (step_label_free hir hi xf hne)
      (((reaches_mono ext hvh).tail edge).trans (reaches_mono ext hrx)), tail_stays hrl⟩
  · intro hih hrl
    rw [hrl] at hir edge
    obtain ⟨x, hx⟩ := tails_of_open hc (open_of_reaches_free (v := i) (h := i) .refl hi)
    obtain ⟨xf, hxi⟩ := tail_spec hx
    have hne : l ≠ x := by
      rintro rfl
      rcases reaches_compare_end hxi (hlv.trans hvh) with p | p
      · exact hih (freeLabel_reaches_eq hi p)
      · exact hih (freeLabel_reaches_eq hf p).symm
    rw [hx]
    exact ⟨tail_eq_of_reaches hc' (step_slot_free hir hi xf hne)
      (((reaches_mono ext hxi).tail edge).trans (reaches_mono ext hlv)), head_stays hih⟩

theorem reaches_of_closed_same_cycle (hc : σ ∈ completions G) (hv : ClosedComponent G v)
    (hcycle : σ.SameCycle v u) : Reaches G v u := by
  obtain ⟨j, hj⟩ := hcycle.exists_nat_pow_eq
  rw [← hj]
  clear hcycle hj
  obtain ⟨next, he, hn⟩ := hv
  have back := return_of_closed_reaches (show ClosedComponent G v from ⟨next, he, hn⟩)
  induction j with
  | zero =>
    rw [pow_zero, one_apply]
    exact .refl
  | succ j ih =>
    rw [orbit_step]
    rcases (back _ ih).cases_head with eq | ⟨a, hza, _⟩
    · rw [eq, hc _ _ he]
      exact .single he
    · rw [hc _ _ hza]
      exact ih.tail hza

theorem closed_singleton_separate : NotSameCycleOfClosedSingleton := by
  intro n G σ v₁ v₂ hc hclosed hsingle hcycle
  have eq := freeSlot_reaches_eq hsingle.2 (reaches_of_closed_same_cycle hc hclosed hcycle)
  subst v₂
  exact open_of_freeSlot hsingle.2 hclosed

theorem closure_separates : ClosureBeforeMerger := by
  intro n G σ v₁ v₂ hc hd hclosed hcycle
  exact hd (hclosed.elim
    (fun h => Or.inl (reaches_of_closed_same_cycle hc h hcycle))
    (fun h => Or.inr (reaches_of_closed_same_cycle hc h hcycle.symm)))

theorem switch_at_heads_half : SwitchHalf := by
  intro n W G S hS hd hready
  obtain ⟨h₁, h₂, hr₁, hf₁, hr₂, hf₂, hp, hb⟩ := hready
  obtain ⟨σ, hσ⟩ := (show ∃ π, π ∈ S from hS)
  have hne : h₁ ≠ h₂ := by
    rintro rfl
    exact hd (reaches_compare_start hσ.1 hr₁ hr₂)
  rw [← deadline_switch W.b (windowPart W.arr) W.rows G hne hf₁ hf₂ hp hb hS]
  apply chance_eq_on_support (uniform_supported S)
  intro π hπ
  have h₁' := reaches_sameCycle hπ.1 hr₁
  have h₂' := reaches_sameCycle hπ.1 hr₂
  exact ⟨fun hv => h₁'.symm.trans (hv.trans h₂'), fun hv => h₁'.trans (hv.trans h₂'.symm)⟩

end LuceCycles.TwoPaths.MarkedPaths
