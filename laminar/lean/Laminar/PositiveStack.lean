/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PositiveGeometry

noncomputable section
namespace Laminar
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

lemma positive_orient_before {n : ℕ} (X : Config n 3) (hpos : AllPositive X)
    {a b c d : Fin n} (hda : d < a) (hab : a < b) (hbc : b < c) : orient X ![a,b,c,d] < 0 := by
  rw [orient_move_last_four]
  exact neg_neg_of_pos (positive_orient_ordered X hpos hda hab hbc)

lemma positive_orient_middle {n : ℕ} (X : Config n 3) (hpos : AllPositive X)
    {a b c d : Fin n} (had : a < d) (hdb : d < b) (hbc : b < c) : 0 < orient X ![a,b,c,d] := by
  rw [orient_move_last_three]
  exact positive_orient_ordered X hpos had hdb hbc

lemma positive_orient_late {n : ℕ} (X : Config n 3) (hpos : AllPositive X)
    {a b c d : Fin n} (hab : a < b) (hbd : b < d) (hdc : d < c) : orient X ![a,b,c,d] < 0 := by
  rw [orient_move_last_two]
  exact neg_neg_of_pos (positive_orient_ordered X hpos hab hbd hdc)

lemma positive_beyond {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X)
    (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
    BeyondOnly X (Finset.univ.filter fun a => a = 0 ∨ j + 1 ≤ (a : ℕ))
      {0, ⟨j + 1, by omega⟩, Fin.last (m + 3)} ⟨j, by omega⟩ := by
  classical
  let p : Fin (m + 4) := ⟨j, by omega⟩
  let q : Fin (m + 4) := ⟨j + 1, by omega⟩
  let r : Fin (m + 4) := ⟨j + 2, by omega⟩
  let l : Fin (m + 4) := Fin.last (m + 3)
  let S : Finset (Fin (m + 4)) := Finset.univ.filter fun a => a = 0 ∨ j + 1 ≤ (a : ℕ)
  let F : Finset (Fin (m + 4)) := {0,q,l}
  have h0p : (0 : Fin (m + 4)) < p := by change 0 < j; omega
  have hpq : p < q := by change j < j + 1; omega
  have hqr : q < r := by change j + 1 < j + 2; omega
  have hrl : r < l := by change j + 2 < m + 3; omega
  have h0q := h0p.trans hpq
  have hql := hqr.trans hrl
  have hFc : F.card = 3 := by simp [F, h0q.ne, (h0q.trans hql).ne, hql.ne]
  have hFS : F ⊆ S := by
    intro a ha
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [S, q, l] <;> omega
  have hrS : r ∈ S := by simp [S, r] <;> omega
  have hrF : r ∉ F := by simp [F, hqr.ne', hrl.ne, (h0q.trans hqr).ne']
  have hrneg := positive_orient_late X hpos h0q hqr hrl
  have hppos := positive_orient_middle X hpos h0p hpq hql
  have between : ∀ a ∈ S, a ∉ F → q < a ∧ a < l := by
    intro a ha haF
    have haS : a = 0 ∨ j + 1 ≤ (a : ℕ) := (Finset.mem_filter.mp ha).2
    have han : a ≠ 0 ∧ a ≠ q ∧ a ≠ l := by simpa [F] using haF
    have hal := a.isLt
    have ha0 := han.1
    have haq : (a : ℕ) ≠ j + 1 := fun h => han.2.1 (Fin.ext h)
    have hal' : (a : ℕ) ≠ m + 3 := fun h => han.2.2 (Fin.ext h)
    change j + 1 < (a : ℕ) ∧ (a : ℕ) < m + 3
    rcases haS with he | he
    · exact False.elim (ha0 he)
    · omega
  change BeyondOnly X S F p
  have hgp := allPositive_gp X (by omega) hpos
  obtain ⟨g, hg, hgr⟩ := gp_normalized_form X hgp hFc hrF
  have hgpos : ∀ a ∈ S, a ∉ F → 0 < g (X a) := by
    intro a ha haF
    have hba := between a ha haF
    exact positive_form_same_sign X g (hg 0 (by simp [F])) (hg q (by simp [F]))
      (hg l (by simp [F])) (by rw [hgr]; norm_num)
      (mul_pos_of_neg_of_neg hrneg (positive_orient_late X hpos h0q hba.1 hba.2))
  refine ⟨⟨hFS, hFc, g, hg, hgpos⟩, ?_, ?_⟩
  · intro f hf hfpos
    have hfr := hfpos r hrS hrF
    have he := form_orient_relation X f 0 q l r p (hf 0 (by simp [F]))
      (hf q (by simp [F])) (hf l (by simp [F]))
    have hm := mul_pos hppos hfr
    have hm' : 0 < orient X ![0,q,l,r] * f (X p) := by linarith
    exact ((mul_pos_iff.mp hm').resolve_left (by rintro ⟨hh, _⟩; linarith)).2
  · intro G hG hne f hf hfpos
    let e := G.orderEmbOfFin hG.2.1
    let a := e 0
    let b := e 1
    let c := e 2
    have hab : a < b := e.strictMono (by decide)
    have hbc : b < c := e.strictMono (by decide)
    have hGa : a ∈ G := G.orderEmbOfFin_mem hG.2.1 0
    have hGb : b ∈ G := G.orderEmbOfFin_mem hG.2.1 1
    have hGc : c ∈ G := G.orderEmbOfFin_mem hG.2.1 2
    have hGe : G = {a,b,c} := by
      ext z
      have hrange := Finset.range_orderEmbOfFin G hG.2.1
      constructor
      · intro hz
        obtain ⟨i, hi⟩ : z ∈ Set.range e := by rw [hrange]; exact hz
        fin_cases i <;> simp_all [a,b,c]
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
    have haS := (Finset.mem_filter.mp (hG.1 hGa)).2
    have hbS := (Finset.mem_filter.mp (hG.1 hGb)).2
    have hcS := (Finset.mem_filter.mp (hG.1 hGc)).2
    have hfa := hf a hGa
    have hfb := hf b hGb
    have hfc := hf c hGc
    by_cases ha0 : a = 0
    · have h0b : (0 : Fin (m + 4)) < b := ha0 ▸ hab
      have hqb : q ≤ b := by
        rcases hbS with hb0 | hbS
        · exact False.elim (h0b.ne' hb0)
        · exact hbS
      have hcl : c ≤ l := by have := c.isLt; change (c : ℕ) ≤ m + 3; omega
      by_cases hqb' : q < b
      · have h0q' : a < q := by simpa [ha0] using h0q
        have hqG : q ∉ G := by rw [hGe]; simp [h0q'.ne', hqb'.ne, (hqb'.trans hbc).ne]
        exact positive_form_same_sign X f hfa hfb hfc (hfpos q (by simp [S,q]) hqG)
          (mul_pos (positive_orient_middle X hpos h0q' hqb' hbc)
            (positive_orient_middle X hpos (by simpa [ha0] using h0p) (hpq.trans_le hqb) hbc))
      · have hqbEq : q = b := le_antisymm hqb (le_of_not_gt hqb')
        by_cases hcl' : c < l
        · have hlG : l ∉ G := by rw [hGe]; simp [(hab.trans (hbc.trans hcl')).ne', (hbc.trans hcl').ne', hcl'.ne']
          exact positive_form_same_sign X f hfa hfb hfc (hfpos l (by simp [S,l] <;> omega) hlG)
            (mul_pos (positive_orient_ordered X hpos hab hbc hcl')
              (positive_orient_middle X hpos (by simpa [ha0] using h0p) (by simpa [hqbEq] using hpq) hbc))
        · have hclEq : c = l := le_antisymm hcl (le_of_not_gt hcl')
          exact False.elim (hne (by rw [hGe, ha0, ← hqbEq, hclEq]))
    · have hqa : q ≤ a := by
        rcases haS with haS | haS
        · exact False.elim (ha0 haS)
        · exact haS
      have h0a := h0q.trans_le hqa
      have h0G : (0 : Fin (m + 4)) ∉ G := by rw [hGe]; simp [h0a.ne, (h0a.trans hab).ne, (h0a.trans (hab.trans hbc)).ne]
      exact positive_form_same_sign X f hfa hfb hfc (hfpos 0 (by simp [S]) h0G)
        (mul_pos_of_neg_of_neg (positive_orient_before X hpos h0a hab hbc)
          (positive_orient_before X hpos (hpq.trans_le hqa) hab hbc))

end Laminar
