/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.GridBridges
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

lemma mem_record_block (N : ℕ) (j : Fin N) (h t : ℕ) (hh : 1 ≤ h) (hhN : h < N) (ht : t < h) :
    h.choose 2+t ∈ record (staircase N) (cycInterval N j.val N) ↔
      if t%2=0 then h < j.val ∨ (j.val < h ∧ t < h-j.val)
      else ¬ (h < j.val ∨ (j.val < h ∧ t < h-j.val)) := by
  obtain ⟨hm,hg⟩ := staircase_lookup N h t hhN ht
  simp only [record,Finset.mem_filter,Finset.mem_range]
  rw [and_iff_right hm]
  unfold recordAt
  rw [List.getElem?_eq_getElem hm]
  simp only [decide_eq_true_eq]
  rw [staircase_splits_iff N j h t hh hhN ht hm,hg]
  split_ifs <;> omega

lemma card_all_except (N a : ℕ) (ha : a < N) :
    (Finset.univ.filter fun j : Fin N => j.val ≠ a).card = N-1 := by
  let k : Fin N := ⟨a,ha⟩
  have he : (Finset.univ.filter fun j : Fin N => j.val ≠ a) = Finset.univ.erase k := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
    have hj : j=k ↔ j.val=a := by simp [k,Fin.ext_iff]
    tauto
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ,Fintype.card_fin]

lemma special_record_count (N p : ℕ) (hN : 3 ≤ N) (hp : 1 ≤ p) (hpN : p ≤ N)
    (hs : p=1 ∨ p=N ∨ N+1=2*p) (e : Fin (stGraph N).edgeCount)
    (he : ((stGraph N).ends e).1 = gridV N p (mu N p) ∨
      ((stGraph N).ends e).2 = gridV N p (mu N p)) :
    (Finset.univ.filter fun j : Fin N => e.val ∈ record (staircase N) (cycInterval N j.val N)).card=N-1 := by
  have hpos := special_incident_position N p hN hp hpN hs e he
  by_cases hp1 : p=1
  · subst p
    have hev : e.val=(1 : ℕ).choose 2+0 := by simpa [pendantPosition,posE] using hpos
    have heq (j : Fin N) : e.val ∈ record (staircase N) (cycInterval N j.val N) ↔ j.val ≠ 1 := by
      rw [hev,mem_record_block N j 1 0 (by omega) (by omega) (by omega)]
      simp only [Nat.zero_mod,↓reduceIte]
      omega
    simp_rw [heq]
    exact card_all_except N 1 (by omega)
  · by_cases hpLast : p=N
    · subst p
      have hev : e.val=(N-1).choose 2+0 := by
        have hh : e.val+1=(N-1).choose 2+1 := by simpa [pendantPosition,hp1,posE] using hpos
        omega
      have heq (j : Fin N) : e.val ∈ record (staircase N) (cycInterval N j.val N) ↔ j.val ≠ N-1 := by
        rw [hev,mem_record_block N j (N-1) 0 (by omega) (by omega) (by omega)]
        simp only [Nat.zero_mod,↓reduceIte]
        have := j.isLt
        omega
      simp_rw [heq]
      exact card_all_except N (N-1) (by omega)
    · have hcenter : N+1=2*p := by omega
      have hmu : mu N p=p-1 := by unfold mu; omega
      have hpc : p+(mu N p-1)=N-1 := by omega
      have ht : 2*(mu N p-1)+1=N-2 := by omega
      have hev : e.val=(N-1).choose 2+(N-2) := by
        have hh : e.val+1=(p+(mu N p-1)).choose 2+2*(mu N p-1)+2 := by
          simpa [pendantPosition,hp1,hpLast,posS] using hpos
        rw [hpc] at hh
        omega
      have htodd : (N-2)%2=1 := by omega
      have heq (j : Fin N) : e.val ∈ record (staircase N) (cycInterval N j.val N) ↔ j.val ≠ 0 := by
        rw [hev,mem_record_block N j (N-1) (N-2) (by omega) (by omega) (by omega)]
        rw [if_neg (by omega)]
        have := j.isLt
        omega
      simp_rw [heq]
      exact card_all_except N 0 (by omega)

lemma staircase_pendant_record_candidate (N : ℕ) (hN : 3 ≤ N)
    (e : Fin (buildGraph N (staircase N)).edgeCount) (k : Fin N)
    (hk : ((buildGraph N (staircase N)).ends e).1 = (buildGraph N (staircase N)).boundary k ∨
      ((buildGraph N (staircase N)).ends e).2 = (buildGraph N (staircase N)).boundary k)
    (hdeg : degree (buildGraph N (staircase N)) ((buildGraph N (staircase N)).boundary k) = 1) :
    (Finset.univ.filter fun j : Fin N =>
      e.val ∈ record (staircase N) (cycInterval N j.val N)).card = N - 1 := by
  rw [boundary_gridV] at hk hdeg
  exact special_record_count N (k.val+1) hN (by omega) (by omega)
    (degree_one_special N (k.val+1) hN (by omega) (by omega) hdeg) e hk

end OG.L4
