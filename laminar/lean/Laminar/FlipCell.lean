/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipDefs
import Laminar.BisectionAffine
import Laminar.CellCounting
import Laminar.FillFixtureProofs

noncomputable section
namespace Laminar
variable {k : ℕ}

lemma flip_pairSplits_iff (X : Config (k + 2) k) (hgp : GeneralPosition X)
    {x y : Fin (k + 2)} (hxy : x ≠ y) :
    PairSplits X Finset.univ x y ↔ SplitPair X hxy := by
  constructor
  · rintro ⟨g, hz, hp, hn⟩
    obtain ⟨r, hr⟩ := form_multiple_side X hgp hxy g (fun m hm hn => hz m (by simp) hm hn)
    have hprod : r ^ 2 * (sideForm X hxy (X x) * sideForm X hxy (X y)) < 0 := by
      nlinarith [mul_neg_of_pos_of_neg hp hn, hr (X x), hr (X y)]
    exact (mul_neg_iff.mp hprod).resolve_right (fun h => (sq_nonneg r).not_gt h.1) |>.2
  · intro hs
    obtain ⟨g, hg⟩ := sideForm_affineMap X hxy
    have hz : ∀ c ∈ (Finset.univ : Finset (Fin (k+2))), c ≠ x → c ≠ y → g (X c) = 0 :=
      fun c _ hx hy => (hg _).trans (sideForm_other_label X hxy hx hy)
    have hprod : g (X x) * g (X y) < 0 := by simpa only [hg, SplitPair] using hs
    rcases mul_neg_iff.mp hprod with h | h
    · exact ⟨g, hz, h.1, h.2⟩
    · exact ⟨-g, by simpa using hz, by simpa using h.1, by simpa using h.2⟩

lemma flip_splitWitness_of_pair (X : Config (k + 2) k)
    {x y : Fin (k + 2)} (hxy : x ≠ y) (hs : PairSplits X Finset.univ x y) :
    ∃ g, SplitWitness X Finset.univ ∅ (Finset.univ \ {x,y}) g := by
  obtain ⟨g, hz, hp, hn⟩ := hs
  refine ⟨g, Finset.subset_univ _, card_others hxy, ?_, ⟨x, by simp, hp⟩,
    ⟨y, by simp, hn⟩, fun F hF => False.elim (Finset.notMem_empty F hF)⟩
  intro c hc
  have hh : c ≠ x ∧ c ≠ y := by simpa using hc
  exact hz c (by simp) hh.1 hh.2

lemma flip_split_children (X : Config (k + 2) k) {τ : Finset (Fin (k + 2))}
    {inh : Finset (Finset (Fin (k + 2)))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X Finset.univ inh τ g) :
    ∃ x y : Fin (k+2), x ≠ y ∧ τ = Finset.univ \ {x,y} ∧
      PairSplits X Finset.univ x y ∧
      childPts X Finset.univ τ g = Finset.univ.erase y ∧
      childPts X Finset.univ τ (-g) = Finset.univ.erase x := by
  classical
  obtain ⟨x, _, hp⟩ := hw.2.2.2.1
  obtain ⟨y, _, hn⟩ := hw.2.2.2.2.1
  have hxy : x ≠ y := by rintro rfl; linarith
  have hxτ : x ∉ τ := fun h => hp.ne' (hw.2.2.1 x h)
  have hyτ : y ∉ τ := fun h => hn.ne (hw.2.2.1 y h)
  have ht : τ = Finset.univ \ {x,y} := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or]
      exact ⟨fun he => hxτ (he ▸ hm), fun he => hyτ (he ▸ hm)⟩
    · rw [card_others hxy, hw.2.1]
  have hz (c : Fin (k+2)) (hx : c ≠ x) (hy : c ≠ y) : g (X c) = 0 :=
    hw.2.2.1 c (by simp [ht, hx, hy])
  refine ⟨x, y, hxy, ht, ⟨g, fun c _ => hz c, hp, hn⟩, ?_, ?_⟩
  · ext c
    by_cases hx : c = x
    · subst c; simp [childPts, ht, hp, hxy]
    by_cases hy : c = y
    · subst c; simp [childPts, ht, hn.not_gt]
    · simp [childPts, ht, hx, hy, hz c hx hy]
  · ext c
    by_cases hx : c = x
    · subst c; simp [childPts, ht, hp.le]
    by_cases hy : c = y
    · subst c; simp [childPts, ht, hn, hxy.symm]
    · simp [childPts, ht, hx, hy, hz c hx hy]

lemma flip_tiling_terminal {n : ℕ} (X : Config n k) {C : Finset (Fin n)}
    {inh T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X C inh T Sp) (hc : Terminal X C inh) :
    T = {C} ∧ Sp = ∅ := by
  cases ht with
  | leaf => exact ⟨rfl, rfl⟩
  | split hw _ _ => exact False.elim (hc _ ⟨_, hw⟩)

lemma flip_splitPair_exists (X : Config (k+2) k) (hk : 1 ≤ k) (hgp : GeneralPosition X) :
    ∃ x y : Fin (k+2), ∃ hxy : x ≠ y, SplitPair X hxy := by
  let a : Fin (k+2) := ⟨0, by omega⟩
  let b : Fin (k+2) := ⟨1, by omega⟩
  let c : Fin (k+2) := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a,b,Fin.ext_iff]
  have hac : a ≠ c := by simp [a,c,Fin.ext_iff]
  have hbc : b ≠ c := by simp [b,c,Fin.ext_iff]
  have ha := lt_or_gt_of_ne (cellCircuit_ne_zero X hgp a)
  have hb := lt_or_gt_of_ne (cellCircuit_ne_zero X hgp b)
  have hc := lt_or_gt_of_ne (cellCircuit_ne_zero X hgp c)
  have hp : 0 < cellCircuit X a * cellCircuit X b ∨
      0 < cellCircuit X a * cellCircuit X c ∨ 0 < cellCircuit X b * cellCircuit X c := by
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      first | exact Or.inl (mul_pos ha hb) | exact Or.inl (mul_pos_of_neg_of_neg ha hb)
            | exact Or.inr (Or.inl (mul_pos ha hc))
            | exact Or.inr (Or.inl (mul_pos_of_neg_of_neg ha hc))
            | exact Or.inr (Or.inr (mul_pos hb hc))
            | exact Or.inr (Or.inr (mul_pos_of_neg_of_neg hb hc))
  rcases hp with hp | hp | hp
  · exact ⟨a,b,hab,(splitPair_iff X hgp hab).mpr hp⟩
  · exact ⟨a,c,hac,(splitPair_iff X hgp hac).mpr hp⟩
  · exact ⟨b,c,hbc,(splitPair_iff X hgp hbc).mpr hp⟩

lemma flip_root_not_terminal (X : Config (k+2) k) (hk : 1 ≤ k) (hgp : GeneralPosition X) :
    ¬ Terminal X Finset.univ ∅ := by
  obtain ⟨x,y,hxy,hs⟩ := flip_splitPair_exists X hk hgp
  obtain ⟨g,hg⟩ := flip_splitWitness_of_pair X hxy ((flip_pairSplits_iff X hgp hxy).mpr hs)
  exact fun h => h _ ⟨g,hg⟩

lemma flip_tiling_pair_iff (X : Config (k+2) k) (hk : 1 ≤ k) (hgp : GeneralPosition X)
    (T : Finset (Finset (Fin (k+2)))) :
    (∃ Sp, Tiling X Finset.univ ∅ T Sp) ↔
      ∃ x y : Fin (k+2), ∃ hxy : x ≠ y, SplitPair X hxy ∧
        T = {Finset.univ.erase x, Finset.univ.erase y} := by
  classical
  constructor
  · rintro ⟨Sp,ht⟩
    cases ht with
    | leaf h => exact False.elim (flip_root_not_terminal X hk hgp h)
    | @split _ _ τ g T₁ T₂ Sp₁ Sp₂ hw ht₁ ht₂ =>
      obtain ⟨x,y,hxy,_,hs,h₁,h₂⟩ := flip_split_children X hw
      have he₁ := (flip_tiling_terminal X ht₁
        (terminal_of_card_le X _ (by rw [h₁]; simp))).1
      have he₂ := (flip_tiling_terminal X ht₂
        (terminal_of_card_le X _ (by rw [h₂]; simp))).1
      exact ⟨x,y,hxy,(flip_pairSplits_iff X hgp hxy).mp hs,
        by simp [he₁,he₂,h₁,h₂,Finset.pair_comm]⟩
  · rintro ⟨x,y,hxy,hs,rfl⟩
    obtain ⟨g,hz,hp,hn⟩ := (flip_pairSplits_iff X hgp hxy).mpr hs
    have hw : SplitWitness X Finset.univ ∅ (Finset.univ \ {x,y}) g := by
      refine ⟨Finset.subset_univ _, card_others hxy, ?_, ⟨x, by simp, hp⟩,
        ⟨y, by simp, hn⟩, fun F hF => False.elim (Finset.notMem_empty F hF)⟩
      intro c hc
      have hh : c ≠ x ∧ c ≠ y := by simpa using hc
      exact hz c (by simp) hh.1 hh.2
    have h₁ : childPts X Finset.univ (Finset.univ \ {x,y}) g = Finset.univ.erase y := by
      ext c
      by_cases hx : c = x
      · subst c; simp [childPts, hp, hxy]
      by_cases hy : c = y
      · subst c; simp [childPts, hn.not_gt]
      · simp [childPts, hx, hy, hz c (by simp) hx hy]
    have h₂ : childPts X Finset.univ (Finset.univ \ {x,y}) (-g) = Finset.univ.erase x := by
      ext c
      by_cases hx : c = x
      · subst c; simp [childPts, hp.le]
      by_cases hy : c = y
      · subst c; simp [childPts, hn, hxy.symm]
      · simp [childPts, hx, hy, hz c (by simp) hx hy]
    have ht := Tiling.split hw
      (Tiling.leaf (terminal_of_card_le X _ (by rw [h₁]; simp)))
      (Tiling.leaf (terminal_of_card_le X _ (by rw [h₂]; simp)))
    rw [h₁,h₂] at ht
    exact ⟨_, by simpa only [Finset.singleton_union, Finset.union_empty,
      Finset.pair_comm] using ht⟩

/-- The unordered pair is recovered from its two complementary simplex tiles. -/
def flip_splitTiles (p : Finset (Fin (k+2))) : Finset (Finset (Fin (k+2))) :=
  p.image (fun x => Finset.univ.erase x)

lemma flip_erase_injective : Function.Injective
    (fun x : Fin (k+2) => (Finset.univ : Finset (Fin (k+2))).erase x) := by
  intro x y h
  change Finset.univ.erase x = Finset.univ.erase y at h
  by_contra hn
  have hm : x ∈ (Finset.univ : Finset (Fin (k+2))).erase y := by simp [hn]
  rw [← h] at hm
  simpa using hm

lemma flip_splitTiles_injective : Function.Injective (@flip_splitTiles k) := by
  exact Finset.image_injective flip_erase_injective

lemma flip_tilings_set (X : Config (k+2) k) (hk : 1 ≤ k) (hgp : GeneralPosition X) :
    {T : Finset (Finset (Fin (k+2))) | ∃ Sp, Tiling X Finset.univ ∅ T Sp} =
      ↑((splitPairs X).image flip_splitTiles) := by
  classical
  ext T
  simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image, flip_tiling_pair_iff X hk hgp]
  constructor
  · rintro ⟨x,y,hxy,hs,rfl⟩
    refine ⟨{x,y}, ?_, by simp [flip_splitTiles]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair hxy⟩, x,y,hxy,rfl,hs⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨x,y,hxy,rfl,hs⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨x,y,hxy,hs,by simp [flip_splitTiles]⟩

theorem cell_tilings {k : ℕ} (X : Config (k + 2) k) (hk : 1 ≤ k) (hgp : GeneralPosition X) :
    {T : Finset (Finset (Fin (k + 2))) | ∃ Sp, Tiling X Finset.univ ∅ T Sp}.ncard =
        (posSide X).card.choose 2 + (negSide X).card.choose 2 ∧
      ∀ T T' : Finset (Finset (Fin (k + 2))), (∃ Sp, Tiling X Finset.univ ∅ T Sp) →
        (∃ Sp, Tiling X Finset.univ ∅ T' Sp) → T ≠ T' → FlipAdj X T T' := by
  classical
  constructor
  · rw [flip_tilings_set X hk hgp, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ flip_splitTiles_injective, splitPairs_card X hgp]
  · intro T T' ht ht' hne
    obtain ⟨x,y,hxy,hs,rfl⟩ := (flip_tiling_pair_iff X hk hgp T).mp ht
    obtain ⟨u,v,huv,hs',he'⟩ := (flip_tiling_pair_iff X hk hgp T').mp ht'
    let A : Finset (Fin (k+2)) := Finset.univ.erase x
    let B : Finset (Fin (k+2)) := Finset.univ.erase y
    have hAB : A ≠ B := fun h => hxy (flip_erase_injective h)
    have hU : A ∪ B = Finset.univ := by
      ext i
      simp only [A,B,Finset.mem_union,Finset.mem_erase,Finset.mem_univ,and_true,iff_true]
      by_cases hi : i = x
      · subst i; exact Or.inr hxy
      · exact Or.inl hi
    have hI : A ∩ B = Finset.univ \ {x,y} := by
      ext i
      simp [A,B]
    have hD : symmDiff A B = {x,y} := by
      ext i
      by_cases hi : i = x
      · subst i; simp [A,B,hxy,hxy.symm,Finset.mem_symmDiff]
      by_cases hj : i = y
      · subst i; simp [A,B,hxy,hxy.symm,Finset.mem_symmDiff]
      · simp [A,B,hi,hj,Finset.mem_symmDiff]
    have hR : resplit {A,B} A B u v = T' := by
      rw [resplit, hU, he']
      simp [hAB]
    refine ⟨A,B,u,v,?_,?_,hR.symm⟩
    · exact ⟨by simp [A],by simp [B],hAB,by simp [A],by simp [B],by rw [hI,card_others hxy]⟩
    · refine ⟨u, by rw [hU]; simp, v, by rw [hU]; simp, huv,rfl,?_,?_⟩
      · rw [hD]
        intro he
        apply hne
        rw [he']
        have hh := congrArg flip_splitTiles he
        simpa [flip_splitTiles] using hh.symm
      · rw [hR]
        exact ht'

end Laminar
