-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.ExceptionalEvents.WindowGeometry

namespace LuceCycles.TwoPaths

/-- The rank and deadline displacement bounds, scaled to natural inequalities. -/
def WindowDisplacement {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n,
    (20 * index (σ i) ≤ 20 * nominalRank W.arr i + W.R ∧
      20 * nominalRank W.arr i ≤ 20 * index (σ i) + W.R) ∧
    (20 * W.b i ≤ 20 * nominalRank W.arr i + W.R ∧
      20 * nominalRank W.arr i ≤ 20 * W.b i + W.R)

private theorem scale_displacement {a b R : ℕ}
    (h : |(a : ℝ) - b| ≤ (R : ℝ) / 20) : 20 * a ≤ 20 * b + R ∧ 20 * b ≤ 20 * a + R := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor
  · exact_mod_cast (show (20 : ℝ) * a ≤ (20 : ℝ) * b + R by linarith)
  · exact_mod_cast (show (20 : ℝ) * b ≤ (20 : ℝ) * a + R by linarith)

theorem window_displacement_of_good {n : ℕ} {W : WindowData n} {A₂ B₁ K d p₀ : ℝ}
    {tx : DeadlineSample n} (hR : W.R = windowR K d)
    (hb : W.b = deadlinesFrom (deadlineObservation tx))
    (hg : tx ∈ GoodEvent W.arr A₂ B₁ K d p₀) : WindowDisplacement W (rankMap tx.1) := by
  intro i
  have h := hg.2.2.2.1 i
  rw [hR, hb]
  exact ⟨scale_displacement h.1, scale_displacement h.2⟩

theorem window_end_lower {n : ℕ} {W : WindowData n} {s₁ : ℕ}
    (hW : WindowRange W s₁) : W.R + W.N ≤ W.s₂ := by
  have h := (hW.2.2.2.2.2 _ (le_refl _) (by omega)).1
  split at h <;> omega

private theorem fastLast_cut_lower {n R j : ℕ}
    (hr : SupplyRange .fastLast n R (j : ℤ)) : n - n / 2 + R ≤ j := by
  have h := hr.1
  simp at h
  omega

theorem window_cut_range {n : ℕ} {W : WindowData n} {s₁ j : ℕ} (hW : WindowRange W s₁)
    (hlo : W.s₂ - W.R - W.N ≤ j) (hhi : j ≤ W.s₂ + W.R) :
    SupplyRange W.arr n W.R (j : ℤ) := by
  have h := window_end_lower hW
  exact hW.2.2.2.2.2 _ (by omega) (by omega)

private def InteriorLabel {n : ℕ} (R : ℕ) (v : Fin n) : Prop :=
  index v + R ≤ n / 2 + 1 ∨ n - n / 2 + R ≤ index v

private theorem interior_of_coordinate {n R s : ℕ} {v : Fin n}
    (hv : windowCoordinate .fastLast v = some s) (hs : n - n / 2 + R ≤ s) :
    InteriorLabel R v := by
  by_cases hl : index v ≤ n / 2
  · have he : n + 1 - index v = s := by simpa [windowCoordinate, hl] using hv
    have hb := window_index_le_size v
    exact Or.inl (by omega)
  · by_cases hh : n - n / 2 < index v
    · have he : index v = s := by simpa [windowCoordinate, hl, hh] using hv
      exact Or.inr (he.symm ▸ hs)
    · simp [windowCoordinate, hl, hh] at hv

private theorem allotted_of_interior {n : ℕ} {W : WindowData n} {σ : Equiv.Perm (Fin n)}
    (hR : 2 ≤ W.R) (hσ : σ ∈ fibre W) (ha : W.arr = .fastLast)
    (hd : WindowDisplacement W σ) {v : Fin n} (hv : InteriorLabel W.R v) :
    (index v ≤ n / 2 ∧ W.rows v = 0) ∨ (n - n / 2 < index v ∧ W.rows v = 1) := by
  have hrow : windowPart .fastLast (σ v) = W.rows v := by
    rw [← ha]
    exact congrFun hσ.2.2 v
  have h := (hd v).1
  have hs := window_index_le_size v
  rw [ha] at h
  change (20 * index (σ v) ≤ 20 * (n + 1 - index v) + W.R ∧
    20 * (n + 1 - index v) ≤ 20 * index (σ v) + W.R) at h
  rcases hv with hlow | hhigh
  · left
    refine ⟨by omega, hrow.symm.trans ((fastLast_part_primary _).mpr ?_)⟩
    omega
  · right
    refine ⟨by omega, hrow.symm.trans ((fastLast_part_secondary _).mpr ?_)⟩
    omega

private theorem cut_singleton_of_unrevealed {n : ℕ} {W : WindowData n} {σ : Equiv.Perm (Fin n)}
    {j : ℕ} {v : Fin n}
    (h : (¬ ((windowPart W.arr (σ v) = 0 ∧ j < index (σ v)) ∨
      (W.arr = .fastLast ∧ windowPart W.arr (σ v) = 1 ∧ W.b v ≤ n - j))) ∧
      (¬ ((windowPart W.arr v = 0 ∧ j < index v) ∨
      (W.arr = .fastLast ∧ windowPart W.arr v = 1 ∧ W.b (σ.symm v) ≤ n - j)))) :
    IsSingleton (cutGraph W.arr j W.b σ) v := by
  obtain ⟨hout, hin⟩ := h
  constructor
  · unfold FreeLabel
    cases he : (cutGraph W.arr j W.b σ).edge v with
    | none => rfl
    | some r =>
      obtain ⟨hr, hk⟩ := cut_edge_iff.mp he
      exact (hout (hr.symm ▸ hk)).elim
  · intro u he
    obtain ⟨hr, hk⟩ := cut_edge_iff.mp he
    have hu : u = σ.symm v := (σ.eq_symm_apply).mpr hr
    exact hin (hu ▸ hk)

theorem initial_singleton_of_displacement {n : ℕ} {W : WindowData n} {s₁ : ℕ}
    {σ : Equiv.Perm (Fin n)} (hR : 2 ≤ W.R) (hW : WindowRange W s₁)
    (hσ : σ ∈ fibre W) (hd : WindowDisplacement W σ) : InitialSingleton W (startGraph W σ) := by
  apply cut_singleton_of_unrevealed
  have hcut := (window_cut_range hW (j := W.s₂ + W.R) (by omega) (le_refl _)).2
  have hstart_le : W.s₂ + W.R ≤ n := by omega
  have hcoord := hW.2.1
  have hmark := hd W.mark₂
  have hsize := window_index_le_size W.mark₂
  have hstart (ha : W.arr = .fastLast) : n - n / 2 + W.R ≤ W.s₂ := by
    have hr := window_cut_range hW (j := W.s₂) (by omega) (by omega)
    rw [ha] at hr
    exact fastLast_cut_lower hr
  have hadm := hσ.2.1 (σ.symm W.mark₂)
  simp only [Equiv.apply_symm_apply] at hadm
  have hrow := congrFun hσ.2.2 W.mark₂
  change windowPart W.arr (σ W.mark₂) = W.rows W.mark₂ at hrow
  cases ha : W.arr with
  | fastFirst =>
    have hs : index W.mark₂ = W.s₂ := Option.some.inj (by simpa [ha, windowCoordinate] using hcoord)
    have h := hmark.1.1
    rw [ha] at h
    change 20 * index (σ W.mark₂) ≤ 20 * index W.mark₂ + W.R at h
    constructor <;> intro hh
    · rcases hh with ⟨_, hj⟩ | ⟨he, _⟩
      · omega
      · simp at he
    · rcases hh with ⟨_, hj⟩ | ⟨he, _⟩
      · omega
      · simp at he
  | fastLast =>
    rw [ha] at hcoord
    have hi := interior_of_coordinate hcoord (hstart ha)
    obtain ⟨hl, hr⟩ | ⟨hh, hr⟩ := allotted_of_interior hR hσ ha hd hi
    · have hs : n + 1 - index W.mark₂ = W.s₂ := by
        simpa [windowCoordinate, hl] using hcoord
      have hp := (fastLast_part_secondary _).mpr hl
      have h := hmark.1.1
      rw [ha] at h
      change 20 * index (σ W.mark₂) ≤ 20 * (n + 1 - index W.mark₂) + W.R at h
      rw [ha, hr] at hrow
      constructor <;> intro bad
      · rcases bad with ⟨_, hj⟩ | ⟨_, hp', _⟩
        · omega
        · rw [hrow] at hp'
          omega
      · rcases bad with ⟨hp', _⟩ | ⟨_, _, hb⟩
        · rw [hp] at hp'
          omega
        · omega
    · have hl : ¬ index W.mark₂ ≤ n / 2 := by omega
      have hs : index W.mark₂ = W.s₂ := by
        simpa [windowCoordinate, hl, hh] using hcoord
      have hp := (fastLast_part_primary _).mpr hh
      have h := hmark.2.2
      rw [ha] at h
      change 20 * (n + 1 - index W.mark₂) ≤ 20 * W.b W.mark₂ + W.R at h
      rw [ha, hr] at hrow
      constructor <;> intro bad
      · rcases bad with ⟨hp', _⟩ | ⟨_, _, hb⟩
        · rw [hrow] at hp'
          omega
        · omega
      · rcases bad with ⟨_, hj⟩ | ⟨_, hp', _⟩
        · omega
        · rw [hp] at hp'
          omega

private theorem incoming_at_checkpoint {n : ℕ} {W : WindowData n} {s : ℕ}
    {σ : Equiv.Perm (Fin n)} (hR : 2 ≤ W.R) (hstart : W.R ≤ W.s₂)
    (hd : WindowDisplacement W σ) {v : Fin n} (hv : windowCoordinate W.arr v = some s) (hs : W.s₂ ≤ s) :
    ¬ FreeSlot (cutGraph W.arr (W.s₂ - W.R) W.b σ) v := by
  intro hfree
  apply hfree (σ.symm v)
  refine cut_edge_iff.mpr ⟨σ.apply_symm_apply v, ?_⟩
  have hvsize := window_index_le_size v
  have hvpos : 0 < index v := Nat.succ_pos v.val
  cases ha : W.arr with
  | fastFirst =>
    have he : index v = s := by simpa [windowCoordinate, ha] using hv
    exact Or.inl ⟨by simp [windowPart], by omega⟩
  | fastLast =>
    rw [ha] at hv
    by_cases hl : index v ≤ n / 2
    · have he : n + 1 - index v = s := by simpa [windowCoordinate, hl] using hv
      have hi := hd (σ.symm v)
      rw [ha, Equiv.apply_symm_apply] at hi
      change (20 * index v ≤ 20 * (n + 1 - index (σ.symm v)) + W.R ∧
        20 * (n + 1 - index (σ.symm v)) ≤ 20 * index v + W.R) ∧
        (20 * W.b (σ.symm v) ≤ 20 * (n + 1 - index (σ.symm v)) + W.R ∧ _) at hi
      exact Or.inr ⟨rfl, (fastLast_part_secondary _).mpr hl, by omega⟩
    · by_cases hh : n - n / 2 < index v
      · have he : index v = s := by simpa [windowCoordinate, hl, hh] using hv
        exact Or.inl ⟨(fastLast_part_primary _).mpr hh, by omega⟩
      · simp [windowCoordinate, hl, hh] at hv

theorem both_incoming_of_displacement {n : ℕ} {W : WindowData n} {s₁ : ℕ}
    {σ : Equiv.Perm (Fin n)} (hR : 2 ≤ W.R) (hW : WindowRange W s₁)
    (hd : WindowDisplacement W σ) :
    BothIncoming W (cutGraph W.arr (W.s₂ - W.R) W.b σ) := by
  have hlo := window_end_lower hW
  have hs : W.R ≤ W.s₂ := by omega
  exact ⟨incoming_at_checkpoint hR hs hd hW.1 hW.2.2.1.le,
    incoming_at_checkpoint hR hs hd hW.2.1 (le_refl _)⟩

private theorem marked_allotted_of_targets {n : ℕ} {W : WindowData n} {s₁ : ℕ}
    {σ : Equiv.Perm (Fin n)} {G : PartialGraph n}
    (hR : 2 ≤ W.R) (hW : WindowRange W s₁) (hσ : σ ∈ fibre W) (hd : WindowDisplacement W σ)
    (hG : W.arr = .fastLast → ∀ u r, G.edge u = some r → InteriorLabel W.R r) :
    MarkedHeadsAllotted W G := by
  classical
  intro ha v hv h hh
  apply allotted_of_interior hR hσ ha hd
  unfold openHead at hh
  have hfound := List.find?_some (p := fun x => decide (FreeLabel G x ∧ Reaches G v x)) hh
  have hreach : Reaches G v h := (of_decide_eq_true hfound).2
  rcases hreach.cases_tail with he | ⟨u, _, hu⟩
  · subst h
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · have hr := hW.2.2.2.2.1
      have hc := hW.1
      rw [ha] at hc hr
      exact interior_of_coordinate hc (fastLast_cut_lower hr)
    · obtain rfl := Set.mem_singleton_iff.mp hv
      have hr := window_cut_range hW (j := W.s₂) (by omega) (by omega)
      have hc := hW.2.1
      rw [ha] at hc hr
      exact interior_of_coordinate hc (fastLast_cut_lower hr)
  · exact hG ha u h hu

theorem marked_allotted_at_cut {n : ℕ} {W : WindowData n} {s₁ j : ℕ}
    {σ : Equiv.Perm (Fin n)} (hR : 2 ≤ W.R) (hW : WindowRange W s₁)
    (hσ : σ ∈ fibre W) (hd : WindowDisplacement W σ) (hrange : SupplyRange W.arr n W.R j) :
    MarkedHeadsAllotted W (cutGraph W.arr j W.b σ) := by
  apply marked_allotted_of_targets hR hW hσ hd
  intro ha u r he
  rw [ha] at hrange
  have hj := fastLast_cut_lower hrange
  have hjle : j ≤ n := by have := hrange.2; omega
  obtain ⟨he, hkeep⟩ := cut_edge_iff.mp he
  have hb := hσ.2.1 u
  rw [he] at hb
  rcases hkeep with ⟨_, hr⟩ | ⟨_, _, hr⟩
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

theorem marked_allotted_at_secondary {n : ℕ} {W : WindowData n} {s₁ : ℕ} {j i : Fin n}
    {σ : Equiv.Perm (Fin n)} (hR : 2 ≤ W.R) (hW : WindowRange W s₁)
    (hσ : σ ∈ fibre W) (hd : WindowDisplacement W σ)
    (hrange : SupplyRange W.arr n W.R (index j)) :
    MarkedHeadsAllotted W (secondaryGraph j i W.b σ) := by
  apply marked_allotted_of_targets hR hW hσ hd
  intro ha u r he
  rw [ha] at hrange
  have hj := fastLast_cut_lower hrange
  have hjle := window_index_le_size j
  obtain ⟨he, (⟨_, hr⟩ | ⟨_, hr⟩) | (rfl | ⟨_, hr, _⟩)⟩ := secondary_edge_iff.mp he
  · exact Or.inr (by omega)
  · have hb := (hσ.2.1 u).trans hr
    rw [he] at hb
    exact Or.inl (by omega)
  · exact Or.inr hj
  · have hb := hσ.2.1 u
    rw [he, hr] at hb
    exact Or.inl (by omega)

end LuceCycles.TwoPaths
