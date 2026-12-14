/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipExchange

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma flip_side_delta (X : Config n 2) (z : Fin 2 → ℝ) (a b : Fin n) :
    side2 (X a) (X b) z = delta X z a b := by
  unfold side2 delta
  ring

lemma flip_side_orient (X : Config n 2) (a b c : Fin n) :
    side2 (X a) (X b) (X c) = orient X ![a,b,c] := by
  have hcons (v : Fin 2 → ℝ) : Fin.cons (α := fun _ : Fin 3 => ℝ) (1 : ℝ) v (2 : Fin 3) = v 1 := rfl
  simp [side2,orient,homog,Matrix.det_fin_three,hcons]
  ring

lemma flip_side_cyclic (p q r : Fin 2 → ℝ) :
    side2 p q r = side2 r p q := by unfold side2; ring

lemma flip_side_swap (p q r : Fin 2 → ℝ) :
    side2 p q r = -side2 p r q := by unfold side2; ring

lemma flip_edge_positive {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3), a < b → b < c → 0 < orient X ![a,b,c])
    (i : Fin (m+2)) (c : Fin (m+3)) (hc₁ : c ≠ i.castSucc) (hc₂ : c ≠ i.succ) :
    0 < side2 (X i.castSucc) (X i.succ) (X c) := by
  by_cases h : c < i.castSucc
  · rw [flip_side_cyclic,flip_side_orient]
    exact hpos _ _ _ h (by simp)
  · rw [flip_side_orient]
    exact hpos _ _ _ (by simp) (by
      have := c.isLt
      simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at *
      have h₁ : c.val ≠ i.val := fun he => hc₁ (Fin.ext he)
      have h₂ : c.val ≠ i.val+1 := fun he => hc₂ (Fin.ext he)
      omega)

lemma flip_last_negative {m : ℕ} (X : Config (m+3) 2)
    (hpos : ∀ a b c : Fin (m+3), a < b → b < c → 0 < orient X ![a,b,c])
    (c : Fin (m+3)) (hc₀ : c ≠ 0) (hcl : c ≠ Fin.last (m+2)) :
    side2 (X 0) (X (Fin.last (m+2))) (X c) < 0 := by
  rw [flip_side_swap,flip_side_orient]
  apply neg_neg_of_pos
  exact hpos _ _ _ (by
    have : c.val ≠ 0 := fun h => hc₀ (Fin.ext h)
    change 0 < c.val; omega) (by
    have : c.val ≠ m+2 := fun h => hcl (Fin.ext h)
    change c.val < m+2; omega)

lemma flip_delta_trans (X : Config n 2) (z : Fin 2 → ℝ) (A B : ℝ)
    (a b c : Fin n)
    (ha : 0 < A*(X a 0-z 0) + B*(X a 1-z 1))
    (hb : 0 < A*(X b 0-z 0) + B*(X b 1-z 1))
    (hc : 0 < A*(X c 0-z 0) + B*(X c 1-z 1))
    (hab : 0 < delta X z a b) (hbc : 0 < delta X z b c) :
    0 < delta X z a c := by
  have he : (A*(X b 0-z 0) + B*(X b 1-z 1))*delta X z a c =
      (A*(X a 0-z 0) + B*(X a 1-z 1))*delta X z b c +
      (A*(X c 0-z 0) + B*(X c 1-z 1))*delta X z a b := by
    unfold delta; ring
  have hp := add_pos (mul_pos ha hbc) (mul_pos hc hab)
  rw [← he] at hp
  exact (mul_pos_iff.mp hp).resolve_right (fun h => hb.not_gt h.1) |>.2

theorem delta_pos_iff {m : ℕ} (X : Config (m + 3) 2)
    (hpos : ∀ a b c : Fin (m + 3), a < b → b < c → 0 < orient X ![a, b, c]) (z : Fin 2 → ℝ) :
    (∀ a b : Fin (m + 3), a < b → 0 < delta X z a b) ↔ BeyondLastEdge X z := by
  constructor
  · intro h
    constructor
    · intro c hc₀ hcl
      rw [flip_side_delta]
      exact mul_neg_of_pos_of_neg (h 0 (Fin.last (m+2)) (by change 0 < m+2; omega))
        (flip_last_negative X hpos c hc₀ hcl)
    · intro i c hc₁ hc₂
      rw [flip_side_delta]
      exact mul_pos (h _ _ (by simp)) (flip_edge_positive X hpos i c hc₁ hc₂)
  · intro h
    have hl : 0 < delta X z 0 (Fin.last (m+2)) := by
      have hn := flip_last_negative X hpos (1 : Fin (m+3)) (by simp [Fin.ext_iff]) (by
        intro he
        have := congrArg Fin.val he
        simp at this <;> omega)
      have hh := h.1 (1 : Fin (m+3)) (by simp [Fin.ext_iff]) (by
        intro he
        have := congrArg Fin.val he
        simp at this <;> omega)
      rw [flip_side_delta] at hh
      exact (mul_neg_iff.mp hh).resolve_right (fun hh => hn.not_gt hh.2) |>.1
    have he : ∀ i : Fin (m+2), 0 < delta X z i.castSucc i.succ := by
      intro i
      have exists_other : ∃ c : Fin (m+3), c ≠ i.castSucc ∧ c ≠ i.succ := by
        by_cases hi : i.val = 0
        · refine ⟨Fin.last (m+2),?_,?_⟩ <;> intro he <;>
            have hh := congrArg Fin.val he <;> simp [hi] at hh <;> omega
        · refine ⟨0,?_,?_⟩
          · intro he; apply hi; have hh := congrArg Fin.val he; simpa using hh.symm
          · intro he; have hh := congrArg Fin.val he; simp at hh
      obtain ⟨c,hc₁,hc₂⟩ := exists_other
      have hp := flip_edge_positive X hpos i c hc₁ hc₂
      have hh := h.2 i c hc₁ hc₂
      rw [flip_side_delta] at hh
      exact (mul_pos_iff.mp hh).resolve_right (fun hh => hp.not_gt hh.2) |>.1
    let A := X (Fin.last (m+2)) 1 - X 0 1
    let B := -(X (Fin.last (m+2)) 0 - X 0 0)
    have hL (c : Fin (m+3)) : 0 < A*(X c 0-z 0) + B*(X c 1-z 1) := by
      have hid : A*(X c 0-z 0) + B*(X c 1-z 1) =
          delta X z 0 (Fin.last (m+2)) - side2 (X 0) (X (Fin.last (m+2))) (X c) := by
        dsimp [A,B,delta,side2]; ring
      rw [hid]
      by_cases hc₀ : c = 0
      · subst c; simpa [side2] using hl
      by_cases hcl : c = Fin.last (m+2)
      · subst c
        have hz : side2 (X 0) (X (Fin.last (m+2))) (X (Fin.last (m+2))) = 0 := by
          unfold side2; ring
        rwa [hz,sub_zero]
      · linarith [flip_last_negative X hpos c hc₀ hcl]
    have hall : ∀ b : Fin (m+3), ∀ a : Fin (m+3), a < b → 0 < delta X z a b := by
      intro b
      induction b using Fin.induction with
      | zero => intro a ha; exact False.elim (by simpa using ha)
      | succ b ih =>
        intro a ha
        by_cases hab : a = b.castSucc
        · subst a; exact he b
        · apply flip_delta_trans X z A B a b.castSucc b.succ (hL _) (hL _) (hL _)
          · apply ih
            have hh : a.val ≠ b.val := fun he => hab (Fin.ext he)
            change a.val < b.val
            change a.val < b.val+1 at ha
            omega
          · exact he b
    exact fun a b => hall b a

end Laminar
