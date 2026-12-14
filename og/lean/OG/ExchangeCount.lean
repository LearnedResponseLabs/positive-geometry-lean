/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ChordCount
import OG.ExchangePivot
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L1

def normChord {N : ℕ} (a b : Fin (2*N)) : ℕ × ℕ :=
  (min a.val b.val, max a.val b.val)

theorem chordSet_two {N : ℕ} (t : Matching N) (p q : Fin (2*N)) :
    chordSet t = insert (normChord p (t.partner p)) (insert (normChord q (t.partner q))
      (outsideChords t {p,t.partner p,q,t.partner q})) := by
  have hlt (a : Fin (2*N)) : min a (t.partner a) < max a (t.partner a) := by
    rcases lt_or_gt_of_ne (t.noFixed a).symm with h | h <;> simp [h.le, h]
  have hp (a : Fin (2*N)) : t.partner (min a (t.partner a)) = max a (t.partner a) := by
    rcases le_total a (t.partner a) with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, t.involutive a]
  have hF : ({min p (t.partner p),max p (t.partner p),min q (t.partner q),max q (t.partner q)} :
      Finset (Fin (2*N))) = {p,t.partner p,q,t.partner q} := by
    simp only [min_def,max_def]
    split_ifs <;> ext v <;> simp only [Finset.mem_insert,Finset.mem_singleton] <;> tauto
  have h := chordSet_split t _ _ _ _ (hlt p) (hlt q) (hp p) (hp q)
  rw [hF] at h
  simpa only [normChord,Fin.coe_min,Fin.coe_max] using h

theorem normChord_notMem {N : ℕ} (t : Matching N) (F : Finset (Fin (2*N)))
    (a b : Fin (2*N)) (ha : a ∈ F) (hb : b ∈ F) : normChord a b ∉ outsideChords t F := by
  rcases le_total a.val b.val with h | h
  · simpa only [normChord,min_eq_left h,max_eq_right h] using outsideChords_notMem t F a b.val ha
  · simpa only [normChord,min_eq_right h,max_eq_left h] using outsideChords_notMem t F b a.val hb

theorem crossWeight_norm_left {N : ℕ} (a b : Fin (2*N)) (c : ℕ × ℕ) :
    crossWeight (normChord a b) c = crossWeight (a.val,b.val) c := by
  simp [crossWeight,normChord,Raw.crosses]

theorem crossWeight_norm_right {N : ℕ} (a b : Fin (2*N)) (c : ℕ × ℕ) :
    crossWeight c (normChord a b) = crossWeight c (a.val,b.val) := by
  rw [crossWeight_symm, crossWeight_norm_left, crossWeight_symm]

/-- Moving a chord endpoint past an empty cyclic gap preserves every spectator crossing. -/
theorem adjacent_spectator {N : ℕ} (p a u v : Fin (2*N))
    (hu : u ≠ p ∧ u ≠ next p) (hv : v ≠ p ∧ v ≠ next p) :
    crossWeight (p.val,a.val) (u.val,v.val) =
      crossWeight ((next p).val,a.val) (u.val,v.val) := by
  have hp := p.isLt; have ha := a.isLt; have hu' := u.isLt; have hv' := v.isLt
  have hq := next_val p
  have hune : u.val ≠ p.val ∧ u.val ≠ (next p).val := by simpa only [ne_eq,Fin.val_inj] using hu
  have hvne : v.val ≠ p.val ∧ v.val ≠ (next p).val := by simpa only [ne_eq,Fin.val_inj] using hv
  simp only [crossWeight,Raw.crosses,min_def,max_def,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  split_ifs at * <;> omega

end OG.L1
