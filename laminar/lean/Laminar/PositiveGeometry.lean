/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFill

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

lemma allPositive_gp (X : Config n 3) (hn : 4 ≤ n) (hpos : AllPositive X) : GeneralPosition X := by
  classical
  intro r hr
  obtain ⟨u, hru, _, hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ r) hr
    (by simpa using hn : 4 ≤ (Finset.univ : Finset (Fin n)).card)
  let e := u.orderIsoOfFin hu
  have hi := (affineIndependent_iff_homog_det (X ∘ u.orderEmbOfFin hu)).mpr
    (hpos _ (u.orderEmbOfFin hu).strictMono).ne'
  have hiu : AffineIndependent ℝ (fun i : u => X i) := (affineIndependent_equiv e.toEquiv).mp hi
  exact hiu.comp_embedding (⟨fun i : r => ⟨i.val, hru i.property⟩,
    fun i j hij => Subtype.ext (congrArg (fun x : u => x.val) hij)⟩ : r ↪ u)

lemma gp_normalized_form (X : Config n k) (hgp : GeneralPosition X)
    {F : Finset (Fin n)} (hc : F.card = k) {q : Fin n} (hq : q ∉ F) :
    ∃ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, (∀ a ∈ F, g (X a) = 0) ∧ g (X q) = 1 := by
  classical
  let T := insert q F
  have hTc : T.card = k + 1 := by simp [T, hq, hc]
  let B : AffineBasis T ℝ (Fin k → ℝ) :=
    ⟨fun i => X i, hgp T (by omega), by
      rw [show Set.range (fun i : T => X i) = X '' (T : Set (Fin n)) by ext y; simp]
      exact gp_span X hgp T (by omega)⟩
  let iq : T := ⟨q, Finset.mem_insert_self _ _⟩
  refine ⟨B.coord iq, ?_, B.coord_apply_eq iq⟩
  intro a ha
  let ia : T := ⟨a, Finset.mem_insert_of_mem ha⟩
  change B.coord iq (B ia) = 0
  exact B.coord_apply_ne (show iq ≠ ia from fun he => hq (by
    have eq : q = a := congrArg Subtype.val he
    simpa only [eq] using ha))

lemma circuit_affine_sum (X : Config n k) (s : Fin (k + 2) → Fin n)
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) : ∑ i, circuitCoeff X s i * g (X (s i)) = 0 := by
  have hc := circuit_relation X s
  have hl := congrArg g.linear hc.2
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hl
  rw [g.decomp]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hc.1, zero_mul, add_zero]
  exact hl

lemma form_orient_relation (X : Config n 3) (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ)
    (a b c d e : Fin n) (ha : g (X a) = 0) (hb : g (X b) = 0) (hc : g (X c) = 0) :
    orient X ![a,b,c,d] * g (X e) = orient X ![a,b,c,e] * g (X d) := by
  have hh := circuit_affine_sum X ![a,b,c,d,e] g
  have h3 : (![a,b,c,d,e] ∘ (3 : Fin 5).succAbove) = ![a,b,c,e] := by
    ext i; fin_cases i <;> rfl
  have h4 : (![a,b,c,d,e] ∘ (4 : Fin 5).succAbove) = ![a,b,c,d] := by
    ext i; fin_cases i <;> rfl
  simp [Fin.sum_univ_succ, ha, hb, hc, circuitCoeff, h3, h4] at hh
  linarith

lemma positive_orient_ordered (X : Config n 3) (hpos : AllPositive X)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    0 < orient X ![a,b,c,d] := by
  apply hpos
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at * <;> order

lemma orient_move_last_two (X : Config n 3) (a b c d : Fin n) :
    orient X ![a,b,c,d] = -orient X ![a,b,d,c] := by
  simp [Fixtures.orient_three]
  ring

lemma orient_move_last_three (X : Config n 3) (a b c d : Fin n) :
    orient X ![a,b,c,d] = orient X ![a,d,b,c] := by
  simp [Fixtures.orient_three]
  ring

lemma orient_move_last_four (X : Config n 3) (a b c d : Fin n) :
    orient X ![a,b,c,d] = -orient X ![d,a,b,c] := by
  simp [Fixtures.orient_three]
  ring

lemma positive_form_same_sign (X : Config n 3) (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ)
    {a b c d e : Fin n} (ha : g (X a) = 0) (hb : g (X b) = 0) (hc : g (X c) = 0)
    (hd : 0 < g (X d))
    (hdet : 0 < orient X ![a,b,c,d] * orient X ![a,b,c,e]) : 0 < g (X e) := by
  have hr := form_orient_relation X g a b c d e ha hb hc
  rcases mul_pos_iff.mp hdet with hp | hn
  · have := mul_pos hp.2 hd
    exact (mul_pos_iff.mp (by linarith : 0 < orient X ![a,b,c,d] * g (X e))).resolve_right
      (by rintro ⟨h, _⟩; linarith) |>.2
  · have := mul_neg_of_neg_of_pos hn.2 hd
    exact (mul_neg_iff.mp (by linarith : orient X ![a,b,c,d] * g (X e) < 0)).resolve_left
      (by rintro ⟨h, _⟩; linarith) |>.2

end Laminar
