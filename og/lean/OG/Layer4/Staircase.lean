/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.PartialPartner
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L4

lemma run_take_step {N : ℕ} (gs : List (Fin (2*N))) (m : ℕ) (hm : m < gs.length) :
    run (emptyMatching N) (gs.take (m+1)) =
      exchange (run (emptyMatching N) (gs.take m)) gs[m] := by
  rw [List.take_succ_eq_append_getElem hm]
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma block_partial (N h : ℕ) (hh : 1 ≤ h) (hhN : h < N)
    (hb : ∀ i, ((run (emptyMatching N) ((staircase N).take (h.choose 2))).partner i).val =
      partialPartner h 0 i.val) (t : ℕ) (ht : t ≤ h) :
    ∀ i, ((run (emptyMatching N) ((staircase N).take (h.choose 2+t))).partner i).val =
      partialPartner h t i.val := by
  induction t with
  | zero => simpa only [Nat.add_zero] using hb
  | succ t ih =>
    have ht' : t < h := by omega
    obtain ⟨hm, hg⟩ := staircase_lookup N h t hhN ht'
    have hs := partial_exchange (run (emptyMatching N) ((staircase N).take (h.choose 2+t)))
      h t hh ht' (staircase N)[h.choose 2+t] hg hhN (ih (by omega))
    intro i
    rw [show h.choose 2+(t+1) = (h.choose 2+t)+1 by omega, run_take_step _ _ hm]
    exact hs i

lemma prefix_sigma (N k : ℕ) (hk : k ≤ N) :
    ∀ i, ((run (emptyMatching N) ((staircase N).take (k.choose 2))).partner i).val = sigmaPartner k i.val := by
  induction k with
  | zero => intro i; simp [run, emptyMatching, sigmaPartner]
  | succ k ih =>
    by_cases hz : k = 0
    · subst k
      intro i
      simp only [Nat.choose_eq_zero_of_lt (by decide : 1 < 2), List.take_zero, run,
        List.foldl_nil, emptyMatching, sigmaPartner]
      split_ifs <;> omega
    · have hk1 : 1 ≤ k := by omega
      have hb : ∀ i, ((run (emptyMatching N) ((staircase N).take (k.choose 2))).partner i).val =
          partialPartner k 0 i.val := by
        intro i; rw [partial_start]; exact ih (by omega) i
      have hp := block_partial N k hk1 (by omega) hb k (le_refl _)
      have he : (k+1).choose 2 = k.choose 2+k := by
        simp [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
      intro i
      rw [he]
      exact (hp i).trans (partial_end k i.val hk1)

lemma staircase_decomp (N m : ℕ) (hm : m < (staircase N).length) :
    ∃ h t, h < N ∧ t < h ∧ m = h.choose 2+t := by
  have hml : m < (staircaseNat N).length := by simpa only [staircase_length, staircaseNat_length] using hm
  clear hm
  induction N with
  | zero => simp [staircaseNat] at hml
  | succ n ih =>
    by_cases hb : m < (staircaseNat n).length
    · obtain ⟨h,t,hh,ht,he⟩ := ih hb
      exact ⟨h,t,by omega,ht,he⟩
    · refine ⟨n,m-(staircaseNat n).length, by omega, ?_, ?_⟩
      · rw [staircaseNat_step, List.length_append, List.length_map, List.length_range] at hml
        omega
      · rw [staircaseNat_length] at *; omega

lemma partial_legal {N : ℕ} (p : Matching N) (h t : ℕ) (hh : 1 ≤ h) (ht : t < h)
    (g : Fin (2*N)) (hgv : g.val = 2*h-1-t) (hhN : h < N)
    (hp : ∀ i, (p.partner i).val = partialPartner h t i.val) : Legal p g := by
  have hqv : (succ g).val = 2*h-t := by
    simp only [succ, hgv]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have ha : (p.partner g).val = h-1-t := by
    rw [hp, hgv]
    unfold partialPartner; split_ifs <;> omega
  have hb : (p.partner (succ g)).val = 2*h+1 := by
    rw [hp, hqv]
    unfold partialPartner; split_ifs <;> omega
  constructor
  · intro he; have he' := congrArg Fin.val he; omega
  · simp only [crosses, Raw.crosses, hgv, hqv, ha, hb, min_def, max_def,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> omega

lemma staircase_legal (N : ℕ) (m : ℕ) (hm : m < (staircase N).length) :
    Legal (run (emptyMatching N) ((staircase N).take m)) (staircase N)[m] := by
  obtain ⟨h,t,hh,ht,he⟩ := staircase_decomp N m hm
  subst m
  have hh1 : 1 ≤ h := by omega
  have hb : ∀ i, ((run (emptyMatching N) ((staircase N).take (h.choose 2))).partner i).val =
      partialPartner h 0 i.val := by
    intro i; rw [partial_start]; exact prefix_sigma N h (by omega) i
  have hp := block_partial N h hh1 hh hb t (by omega)
  have hg := staircase_lookup N h t hh ht
  exact partial_legal _ h t hh1 ht _ hg.choose_spec hh hp

lemma prefix_encode (N k : ℕ) (hk : k ≤ N) :
    (run (emptyMatching N) ((staircase N).take (k.choose 2))).encode = sigmaList N k := by
  apply List.ext_getElem
  · simp [Matching.encode, sigmaList]
  · intro i hi hi'
    have hib : i < 2*N := by simpa only [L1.encode_length] using hi
    have hget := L1.encode_get (run (emptyMatching N) ((staircase N).take (k.choose 2))) ⟨i,hib⟩
    rw [List.getD_eq_getElem _ _ hi] at hget
    rw [hget, prefix_sigma N k hk]
    simp [sigmaList, sigmaPartner]

lemma staircase_top (N : ℕ) : run (emptyMatching N) (staircase N) = top N := by
  apply L1.matching_eq
  funext i
  apply Fin.ext
  have h := prefix_sigma N N (le_refl _) i
  rw [← staircase_length, List.take_length] at h
  rw [h]
  simp only [sigmaPartner, top]
  have hi := i.isLt
  split_ifs <;> omega

lemma xing_empty (N : ℕ) : xing (emptyMatching N) = 0 := by
  have hd := L1.xing_double (emptyMatching N)
  have hz : L1.doubleCross (L1.chordSet (emptyMatching N)) = 0 := by
    unfold L1.doubleCross
    apply Finset.sum_eq_zero
    intro c hc
    obtain ⟨i,rfl,hi⟩ := (L1.mem_chordSet _ c).mp hc
    have he : ((emptyMatching N).partner i).val = i.val+1 := by
      change i.val < (if i.val % 2 = 0 then i.val+1 else i.val-1) at hi
      simp only [emptyMatching]
      split_ifs at hi ⊢ <;> omega
    apply Finset.sum_eq_zero
    intro d hd
    simp only [L1.crossWeight, Raw.crosses, he, min_def, max_def,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> omega
  omega

lemma staircase_xing (N : ℕ) (m : ℕ) (hm : m ≤ (staircase N).length) :
    xing (run (emptyMatching N) ((staircase N).take m)) = m := by
  induction m with
  | zero => simpa only [List.take_zero, run, List.foldl_nil] using xing_empty N
  | succ m ih =>
    have hm' : m < (staircase N).length := by omega
    have hl := staircase_legal N m hm'
    rw [run_take_step _ _ hm']
    rw [(exchange_xing_candidate _ _ hl.1).1 hl.2, ih (by omega)]

end OG.L4
