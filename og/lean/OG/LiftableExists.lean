/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Trichotomy
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem next_next_ne {N : ℕ} (hN : 2 ≤ N) (i : Fin (2*N)) : next (next i) ≠ i := by
  intro h
  have hi := i.isLt
  have hq := next_val i
  have hr := next_val (next i)
  have he := congrArg Fin.val h
  split_ifs at * <;> omega

theorem paired_next_liftable {N : ℕ} (hN : 2 ≤ N) (t : Matching N) (i : Fin (2*N))
    (hi : t.partner i = next i) : liftable t (next i) := by
  apply (liftable_iff_order t (next i)).mpr
  have hq : t.partner (next i) = i := by rw [← hi,t.involutive]
  rw [hq]
  have hri := next_next_ne hN i
  have hn : (t.partner (next (next i))).val ≠ (next (next i)).val :=
    fun h => t.noFixed _ (Fin.ext h)
  have hni : (t.partner (next (next i))).val ≠ i.val := by
    intro h
    have he := congrArg t.partner (Fin.ext h)
    rw [t.involutive,hi] at he
    exact next_ne (next i) he
  have hnq : (t.partner (next (next i))).val ≠ (next i).val := by
    intro h
    have he := congrArg t.partner (Fin.ext h)
    rw [t.involutive,hq] at he
    exact hri he
  have hp := i.isLt; have hq' := (next i).isLt
  have hr := (next (next i)).isLt; have ha := (t.partner (next (next i))).isLt
  have hvq := next_val i; have hvr := next_val (next i)
  unfold before
  rw [step_formula (next i).isLt (next (next i)).isLt,
    step_formula (next i).isLt (t.partner (next (next i))).isLt,
    step_formula (next i).isLt i.isLt]
  split_ifs at * <;> omega

theorem no_liftable_allB {N : ℕ} (hN : 2 ≤ N) (t : Matching N)
    (hA : ∀ i, ¬ liftable t i) : ∀ i, stateB t i := by
  intro i
  have hC : Raw.stateC t.encode i.val = false := by
    by_contra h
    have he : t.partner i = next i := by
      have hh : Raw.stateC t.encode i.val = true := by cases he : Raw.stateC t.encode i.val <;> simp_all
      simpa only [Raw.stateC,encode_length,encode_get,beq_iff_eq,← Fin.val_inj,next] using hh
    exact hA (next i) (paired_next_liftable hN t i he)
  have hh := hA i
  simp only [liftable,Raw.liftable,hC,Bool.not_false,Bool.true_and,Bool.not_eq_true',Bool.not_eq_false] at hh
  exact hh

theorem stateB_distance_le {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : stateB t i) :
    Raw.step (2*N) i.val (t.partner i).val ≤
      Raw.step (2*N) (next i).val (t.partner (next i)).val := by
  have ho := (stateB_iff_order t i).mp hi
  unfold before at ho
  rw [step_formula i.isLt (next i).isLt,step_formula i.isLt (t.partner i).isLt,
    step_formula i.isLt (t.partner (next i)).isLt] at ho
  rw [step_formula i.isLt (t.partner i).isLt,
    step_formula (next i).isLt (t.partner (next i)).isLt]
  have hp := i.isLt; have hq := (next i).isLt
  have ha := (t.partner i).isLt; have hb := (t.partner (next i)).isLt
  have hv := next_val i
  split_ifs at * <;> omega

theorem cyclic_le_constant {m : ℕ} (hm : 0 < m) (f : Fin m → ℕ)
    (hs : ∀ i, f i ≤ f ⟨(i.val+1)%m, Nat.mod_lt _ hm⟩) : ∀ i j, f i = f j := by
  cases m with
  | zero => omega
  | succ n =>
    have hmono : Monotone f := Fin.monotone_iff_le_succ.mpr (by
      intro i
      have h := hs i.castSucc
      have he : (⟨(i.castSucc.val+1)%(n+1), Nat.mod_lt _ hm⟩ : Fin (n+1)) = i.succ := by
        apply Fin.ext
        simp only [Fin.val_castSucc, Fin.val_succ]
        exact Nat.mod_eq_of_lt (by omega)
      rwa [he] at h)
    have hwrap : f (Fin.last n) ≤ f 0 := by simpa using hs (Fin.last n)
    have hc (i : Fin (n+1)) : f i = f 0 :=
      le_antisymm ((hmono (Fin.le_last i)).trans hwrap) (hmono (Fin.zero_le i))
    intro i j
    exact (hc i).trans (hc j).symm

theorem allB_top {N : ℕ} (t : Matching N) (hB : ∀ i, stateB t i) : t = top N := by
  apply matching_eq
  funext i
  have hpos : 0 < 2*N := Nat.zero_lt_of_lt i.isLt
  let f : Fin (2*N) → ℕ := fun j => Raw.step (2*N) j.val (t.partner j).val
  have hc : ∀ a b, f a = f b := cyclic_le_constant hpos f (fun j => stateB_distance_le t j (hB j))
  have he := hc i (t.partner i)
  have hn : (t.partner i).val ≠ i.val := fun h => t.noFixed i (Fin.ext h)
  have hip := i.isLt; have htp := (t.partner i).isLt
  dsimp only [f] at he
  rw [t.involutive i,step_formula i.isLt (t.partner i).isLt,
    step_formula (t.partner i).isLt i.isLt] at he
  apply Fin.ext
  simp only [top]
  split_ifs at * <;> omega

theorem no_liftable_top {N : ℕ} (t : Matching N) (hA : ∀ i, ¬ liftable t i) : t = top N := by
  by_cases hN : 2 ≤ N
  · exact allB_top t (no_liftable_allB hN t hA)
  · apply matching_eq
    funext i
    have hi := i.isLt
    have ht := (t.partner i).isLt
    have hn : (t.partner i).val ≠ i.val := fun h => t.noFixed i (Fin.ext h)
    apply Fin.ext
    simp only [top]
    split_ifs <;> omega

theorem top_no_liftable {N : ℕ} (i : Fin (2*N)) : ¬ liftable (top N) i := by
  intro hi
  have ho := liftable_order (top N) i hi
  have hp := i.isLt; have hq := (next i).isLt
  have hv := next_val i
  unfold before at ho
  rw [step_formula i.isLt (next i).isLt,step_formula i.isLt ((top N).partner (next i)).isLt,
    step_formula i.isLt ((top N).partner i).isLt] at ho
  simp only [top] at ho
  split_ifs at * <;> omega

end OG.L1
namespace OG

theorem liftable_exists {N : ℕ} (t : Matching N) (h : t ≠ top N) :
    ∃ i, liftable t i := by
  by_contra hn
  push_neg at hn
  exact h (L1.no_liftable_top t hn)

theorem A_empty_iff_top {N : ℕ} (t : Matching N) :
    (∀ i, ¬ liftable t i) ↔ t = top N := by
  constructor
  · exact L1.no_liftable_top t
  · rintro rfl
    exact L1.top_no_liftable

end OG
#print axioms OG.liftable_exists
#print axioms OG.A_empty_iff_top
