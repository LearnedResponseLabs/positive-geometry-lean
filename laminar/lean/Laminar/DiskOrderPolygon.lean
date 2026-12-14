/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskOrderAffine

noncomputable section
namespace Laminar

lemma disk_adjacent_areas {m : ℕ} (v : Fin (m+3) → Fin 2 → ℝ)
    (hbase : 0 < diskArea (v 0) (v 1) (v 2))
    (hs : ∀ i j k, j ≠ i → j ≠ finRotate (m+3) i →
      k ≠ i → k ≠ finRotate (m+3) i →
      0 < diskArea (v i) (v (finRotate (m+3) i)) (v j) *
        diskArea (v i) (v (finRotate (m+3) i)) (v k)) :
    ∀ (k : ℕ) (hk : k < m+1),
      0 < diskArea (v 0) (v ⟨k+1,by omega⟩) (v ⟨k+2,by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have htwo : (⟨2,by omega⟩ : Fin (m+3)) = 2 := by
      apply Fin.ext; change 2 = 2 % (m+3); rw [Nat.mod_eq_of_lt (by omega : 2 < m+3)]
    have hone : (⟨1,by omega⟩ : Fin (m+3)) = 1 := by
      apply Fin.ext; change 1 = 1 % (m+3); rw [Nat.mod_eq_of_lt (by omega : 1 < m+3)]
    change 0 < diskArea (v 0) (v ⟨1,_⟩) (v ⟨2,_⟩)
    rw [hone,htwo]; exact hbase
  | succ k ih =>
    intro hk
    have hp := ih (by omega)
    let a : Fin (m+3) := ⟨k+1,by omega⟩
    let b : Fin (m+3) := ⟨k+2,by omega⟩
    let c : Fin (m+3) := ⟨k+3,by omega⟩
    have hab : finRotate (m+3) a = b := finRotate_of_lt (by omega)
    have hbc : finRotate (m+3) b = c := finRotate_of_lt (by omega)
    have h0a : (0 : Fin (m+3)) ≠ a := by intro h; have := congrArg Fin.val h; dsimp [a] at this; omega
    have h0b : (0 : Fin (m+3)) ≠ b := by intro h; have := congrArg Fin.val h; dsimp [b] at this; omega
    have h0c : (0 : Fin (m+3)) ≠ c := by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega
    have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a,c] at this; omega
    have hab' : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a,b] at this; omega
    have hbc' : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b,c] at this; omega
    have h1 := hs a 0 c h0a (hab ▸ h0b) hac.symm (hab ▸ hbc'.symm)
    rw [hab] at h1
    have hp' : 0 < diskArea (v a) (v b) (v 0) := by
      rw [← disk_area_cyclic]; exact hp
    have ht : 0 < diskArea (v a) (v b) (v c) := (mul_pos_iff_of_pos_left hp').mp h1
    have h2 := hs b a 0 hab' (hbc ▸ hac) h0b (hbc ▸ h0c)
    rw [hbc] at h2
    have ht' : 0 < diskArea (v b) (v c) (v a) := by
      rw [← disk_area_cyclic]; exact ht
    have hu := (mul_pos_iff_of_pos_left ht').mp h2
    rw [← disk_area_cyclic] at hu
    exact hu

lemma disk_radial_areas {m : ℕ} (v : Fin (m+3) → Fin 2 → ℝ)
    (hzero : v 0 = 0)
    (hmass : ∀ i, i ≠ 0 → 0 < v i 0 + v i 1)
    (hadj : ∀ (k : ℕ) (hk : k < m+1),
      0 < diskArea (v 0) (v ⟨k+1,by omega⟩) (v ⟨k+2,by omega⟩)) :
    ∀ i j, (0 : Fin (m+3)) < i → i < j →
      0 < v i 0 * v j 1 - v i 1 * v j 0 := by
  let f : Fin (m+2) → ℝ := fun i => v i.succ 1 / (v i.succ 0 + v i.succ 1)
  have hf : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h1 := hmass i.castSucc.succ (by intro hh; have := congrArg Fin.val hh; simp at this)
    have h2 := hmass i.succ.succ (by intro hh; have := congrArg Fin.val hh; simp at this)
    apply (div_lt_div_iff₀ h1 h2).mpr
    have hh := hadj i.val i.isLt
    simp only [diskArea,hzero,Pi.zero_apply,sub_zero] at hh
    change v ⟨i.val+1,_⟩ 1 * (v ⟨i.val+2,_⟩ 0 + v ⟨i.val+2,_⟩ 1) <
      v ⟨i.val+2,_⟩ 1 * (v ⟨i.val+1,_⟩ 0 + v ⟨i.val+1,_⟩ 1)
    nlinarith
  intro i j hi hij
  let ii : Fin (m+2) := ⟨i.val-1,by have := i.isLt; have := hi; simp only [Fin.lt_def,Fin.val_zero] at this; omega⟩
  let jj : Fin (m+2) := ⟨j.val-1,by have := j.isLt; have := hij; simp only [Fin.lt_def] at this; omega⟩
  have hei : ii.succ = i := by apply Fin.ext; dsimp [ii]; have := hi; simp only [Fin.lt_def,Fin.val_zero] at this; omega
  have hej : jj.succ = j := by apply Fin.ext; dsimp [jj]; have := hij; have := hi; simp only [Fin.lt_def,Fin.val_zero] at *; omega
  have hij' : ii < jj := by change i.val-1 < j.val-1; have := hi; have := hij; simp only [Fin.lt_def,Fin.val_zero] at *; omega
  have hh := hf hij'
  change v ii.succ 1 / (v ii.succ 0+v ii.succ 1) < v jj.succ 1 / (v jj.succ 0+v jj.succ 1) at hh
  rw [hei,hej] at hh
  have h1 := hmass i (ne_of_gt hi)
  have h2 := hmass j (ne_of_gt (lt_trans hi hij))
  have hh' := (div_lt_div_iff₀ h1 h2).mp hh
  nlinarith

lemma disk_all_areas {m : ℕ} (v : Fin (m+3) → Fin 2 → ℝ)
    (hzero : v 0 = 0)
    (hrad : ∀ i j, (0 : Fin (m+3)) < i → i < j →
      0 < v i 0 * v j 1 - v i 1 * v j 0)
    (hs : ∀ j, ∃ a b d : ℝ,
      a * v j 0 + b * v j 1 + d = 0 ∧
      a * v (finRotate (m+3) j) 0 + b * v (finRotate (m+3) j) 1 + d = 0 ∧
      ∀ i, i ≠ j → i ≠ finRotate (m+3) j → 0 < a * v i 0 + b * v i 1 + d) :
    ∀ i j k, i < j → j < k → 0 < diskArea (v i) (v j) (v k) := by
  intro i j k hij hjk
  have hj0 : (0 : Fin (m+3)) < j := lt_of_le_of_lt (Fin.zero_le _) hij
  by_cases hi : i = 0
  · subst i
    simpa [diskArea,hzero] using hrad j k hj0 hjk
  have hi0 : (0 : Fin (m+3)) < i := Fin.pos_iff_ne_zero.mpr hi
  have h1 := hrad i j hi0 hij
  have h2 := hrad j k hj0 hjk
  have h3 := hrad i k hi0 (lt_trans hij hjk)
  obtain ⟨a,b,d,hj,hn,hpos⟩ := hs j
  have hnval : (finRotate (m+3) j).val = j.val+1 :=
    coe_finRotate_of_ne_last (by intro hh; have := congrArg Fin.val hh; have := hjk; simp only [Fin.lt_def,Fin.val_last] at *; omega)
  have hin : i ≠ finRotate (m+3) j := by intro hh; have := congrArg Fin.val hh; have := hij; simp only [Fin.lt_def] at this; omega
  have h0n : (0 : Fin (m+3)) ≠ finRotate (m+3) j := by intro hh; have := congrArg Fin.val hh; simp only [Fin.val_zero] at this; omega
  have hdi : 0 < a*v i 0+b*v i 1+d := hpos i (ne_of_lt hij) hin
  have hd : 0 < d := by simpa [hzero] using hpos 0 (ne_of_lt hj0) h0n
  have hdk : 0 ≤ a*v k 0+b*v k 1+d := by
    by_cases hh : k = finRotate (m+3) j
    · rw [hh,hn]
    · exact (hpos k (ne_of_gt hjk) hh).le
  by_contra hh
  have harea : diskArea (v i) (v j) (v k) ≤ 0 := le_of_not_gt hh
  let D := v i 0*v k 1-v i 1*v k 0
  let E := v i 0*v j 1-v i 1*v j 0
  let F := v j 0*v k 1-v j 1*v k 0
  have hrest : 0 ≤ D-F-E := by dsimp [D,E,F]; dsimp [diskArea] at harea; nlinarith
  have heq : F*(a*v i 0+b*v i 1+d) + E*(a*v k 0+b*v k 1+d) + (D-F-E)*d = 0 := by
    dsimp [D,E,F]
    linear_combination (v i 0*v k 1-v i 1*v k 0)*hj
  have hp : 0 < F*(a*v i 0+b*v i 1+d) := mul_pos h2 hdi
  have hq : 0 ≤ E*(a*v k 0+b*v k 1+d) := mul_nonneg h1.le hdk
  have hr : 0 ≤ (D-F-E)*d := mul_nonneg hrest hd.le
  linarith

end Laminar
