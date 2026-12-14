/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistConstruct

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

def coexistOrient (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (s : Bool) : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
  if s then g else -g

lemma coexistOrient_pos {X : Config n 3} {S : Finset (Fin n)} {c : Fin n → Bool}
    {g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hg : CoexistSeparates X S c g)
    {i : Fin n} (hi : i ∈ S) {s : Bool} (he : c i = s) : 0 < coexistOrient g s (X i) := by
  cases s
  · change 0 < -g (X i)
    exact neg_pos.mpr ((hg i hi).2 he)
  · exact (hg i hi).1 he

lemma coexistOrient_neg {X : Config n 3} {S : Finset (Fin n)} {c : Fin n → Bool}
    {g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hg : CoexistSeparates X S c g)
    {i : Fin n} (hi : i ∈ S) {s : Bool} (he : c i = !s) : coexistOrient g s (X i) < 0 := by
  cases s
  · change -g (X i) < 0
    exact neg_neg_of_pos ((hg i hi).1 he)
  · exact (hg i hi).2 he

lemma coexistOrient_sign (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (s : Bool) (y : Fin 3 → ℝ) :
    0 < coexistOrient g s y ↔ (s = true → 0 < g y) ∧ (s = false → g y < 0) := by
  cases s <;> simp [coexistOrient, AffineMap.coe_neg]

lemma coexistRatioDiff_orient (g₁ g₂ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (s t : Bool) (x y : Fin 3 → ℝ) :
    coexistRatioDiff (coexistOrient g₁ s) (coexistOrient g₂ t) x y = coexistRatioDiff g₁ g₂ x y := by
  cases s <;> cases t <;>
    simp [coexistOrient, coexistRatioDiff_neg_left, coexistRatioDiff_neg_right]

lemma coexist_bool_eq_not {s t : Bool} (h : s ≠ t) : s = !t := by
  cases s <;> cases t <;> simp_all

/-- Extend the two-plane realization invariant across one abstract stacking step. -/
lemma coexist_stack_data {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    {c₁ c₂ : Fin n → Bool}
    (h₁ : Balanced (insert (insert p F) K) c₁)
    (h₂ : Balanced (insert (insert p F) K) c₂)
    (h₃ : Balanced (insert (insert p F) K) fun i => c₁ i ^^ c₂ i)
    (hthin : Thin (insert (insert p F) K) fun i => c₁ i ^^ c₂ i)
    (ih : ∀ R, CoexistOrder R → CoexistData S K c₁ c₂ R)
    {R : Fin n → Fin n → Prop} (hR : CoexistOrder R) :
    CoexistData (insert p S) (insert (insert p F) K) c₁ c₂ R := by
  obtain ⟨U, ⟨hUK, hFU⟩, huniq⟩ := hu
  have hu' : ∃! T, T ∈ K ∧ F ⊆ T := ⟨U, ⟨hUK, hFU⟩, huniq⟩
  have hFS : F ⊆ S := hFU.trans (h.tile_subset U hUK)
  have hpF : p ∉ F := fun hm => hp (hFS hm)
  have hnew₁ := h₁ (insert p F) (Finset.mem_insert_self _ _)
  have hnew₂ := h₂ (insert p F) (Finset.mem_insert_self _ _)
  have hnew₃ := h₃ (insert p F) (Finset.mem_insert_self _ _)
  obtain ⟨a, b, c, hFeq, hab, hac, hbc, ha₁, ha₂, hb₁, hb₂, hc₁, hc₂⟩ :=
    coexist_face_labels hF hpF hnew₁ hnew₂ hnew₃
  have haF : a ∈ F := by simp [hFeq]
  have hbF : b ∈ F := by simp [hFeq]
  have hcF : c ∈ F := by simp [hFeq]
  have hmono : (c₁ b ^^ c₂ b) = (c₁ c ^^ c₂ c) := by
    rw [hb₁, hb₂, hc₁, hc₂]
    cases c₁ p <;> cases c₂ p <;> rfl
  have hcount := coexist_edge_once_before h hp ⟨U, hUK, hFU⟩ hthin hbF hcF hbc hmono
  obtain ⟨X, g₁, g₂, hgp, hstack, hs₁, hs₂, horders⟩ :=
    ih (coexistSetOrder R b c) (coexistSetOrder_order hR hbc)
  let f₁ := coexistOrient g₁ (c₁ p)
  let f₂ := coexistOrient g₂ (c₂ p)
  have hna₁ : f₁ (X a) < 0 := coexistOrient_neg hs₁ (hFS haF) ha₁
  have hna₂ : f₂ (X a) < 0 := coexistOrient_neg hs₂ (hFS haF) ha₂
  have hnb₁ : f₁ (X b) < 0 := coexistOrient_neg hs₁ (hFS hbF) hb₁
  have hpb₂ : 0 < f₂ (X b) := coexistOrient_pos hs₂ (hFS hbF) hb₂
  have hpc₁ : 0 < f₁ (X c) := coexistOrient_pos hs₁ (hFS hcF) hc₁
  have hnc₂ : f₂ (X c) < 0 := coexistOrient_neg hs₂ (hFS hcF) hc₂
  have hdiff : 0 < coexistRatioDiff f₁ f₂ (X c) (X b) := by
    rw [coexistRatioDiff_orient]
    exact (horders c b hbc.symm hmono.symm (by simpa only [and_comm] using hcount)).mpr
      (coexistSetOrder_forward R b c)
  have hcross : (-f₁ (X b)) * (-f₂ (X c)) < f₁ (X c) * f₂ (X b) := by
    dsimp only [coexistRatioDiff] at hdiff
    rw [abs_of_pos hpc₁, abs_of_pos hpb₂, abs_of_neg hnc₂, abs_of_neg hnb₁] at hdiff
    nlinarith
  let direction := decide (¬ R a p)
  obtain ⟨Y, hY, hstackY, he, hyp₁, hyp₂, hdir⟩ :=
    coexist_extend_corner h hp hF hu' X hgp hstack haF hbF hcF f₁ f₂
      (neg_pos.mpr hna₁) (neg_pos.mpr hna₂) (neg_pos.mpr hnb₁) hpb₂ hpc₁ (neg_pos.mpr hnc₂)
      (by ring) (by ring) (by ring) rfl rfl (by ring) hcross direction
  have hsep (c : Fin n → Bool) (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ)
      (hs : CoexistSeparates X S c g) (hy : 0 < coexistOrient g (c p) (Y p)) :
      CoexistSeparates Y (insert p S) c g := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (coexistOrient_sign g _ _).mp hy
    · rw [← he i hi]
      exact hs i hi
  have hap : a ≠ p := fun hh => hp (hh ▸ hFS haF)
  have hratio : coexistRatioDiff g₁ g₂ (Y a) (Y p) =
      -(f₁ (X a) * f₂ (Y p) - f₂ (X a) * f₁ (Y p)) := by
    rw [← he a (hFS haF), ← coexistRatioDiff_orient g₁ g₂ (c₁ p) (c₂ p)]
    change |f₁ (X a)| * |f₂ (Y p)| - |f₂ (X a)| * |f₁ (Y p)| = _
    rw [abs_of_neg hna₁, abs_of_neg hna₂, abs_of_pos hyp₁, abs_of_pos hyp₂]
    ring
  have hpos : R a p → 0 < coexistRatioDiff g₁ g₂ (Y a) (Y p) := by
    intro hh
    have hd := hdir
    simp only [direction, hh, not_true_eq_false, decide_false, Bool.false_eq_true, if_false] at hd
    rw [hratio]
    linarith
  have hneg : ¬R a p → coexistRatioDiff g₁ g₂ (Y a) (Y p) < 0 := by
    intro hh
    have hd := hdir
    simp only [direction, hh, not_false_eq_true, decide_true, if_true] at hd
    rw [hratio]
    linarith
  have hmatchAP : (0 < coexistRatioDiff g₁ g₂ (Y a) (Y p)) ↔ R a p := by
    constructor
    · intro hh
      by_contra hn
      linarith [hneg hn]
    · exact hpos
  have hmatchPA : (0 < coexistRatioDiff g₁ g₂ (Y p) (Y a)) ↔ R p a := by
    rw [coexistRatioDiff_swap, hR p a hap.symm]
    constructor
    · intro hh hn
      linarith [hpos hn]
    · intro hn
      linarith [hneg hn]
  have hnewCard : (insert p F).card = 4 := by simp [hpF, hF]
  have hpartner {v : Fin n} (hv : v ∈ F) (hvp : v ≠ p)
      (hmono : (c₁ p ^^ c₂ p) = (c₁ v ^^ c₂ v)) : v = a := by
    obtain ⟨hv₁, hv₂⟩ := coexist_xor_edge_mixed hnewCard hnew₁ hnew₂ hnew₃
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hv) hvp.symm hmono
    apply coexist_pair_injective hnewCard hnew₁ hnew₂ hnew₃
      (Finset.mem_insert_of_mem hv) (Finset.mem_insert_of_mem haF)
    · rw [ha₁]
      exact coexist_bool_eq_not hv₁.symm
    · rw [ha₂]
      exact coexist_bool_eq_not hv₂.symm
  refine ⟨Y, g₁, g₂, hY, hstackY, hsep c₁ g₁ hs₁ hyp₁, hsep c₂ g₂ hs₂ hyp₂, ?_⟩
  intro u v huv huvmono huvcount
  by_cases hup : u = p
  · subst u
    have hvF := coexist_singleton_new_endpoint h hp huv.symm huvcount
    have hv := hpartner hvF huv.symm huvmono
    subst v
    exact hmatchPA
  by_cases hvp : v = p
  · subst v
    have huF := coexist_singleton_new_endpoint h hp huv
      (by simpa only [and_comm] using huvcount)
    have hu := hpartner huF huv huvmono.symm
    subst u
    exact hmatchAP
  obtain ⟨huS, hvS, hOld, hnF⟩ := coexist_singleton_old_edge h hp ⟨U, hUK, hFU⟩ hup hvp huvcount
  have hcb : ¬ (u = c ∧ v = b) := by rintro ⟨rfl, rfl⟩; exact hnF ⟨hcF, hbF⟩
  have hbc' : ¬ (u = b ∧ v = c) := by rintro ⟨rfl, rfl⟩; exact hnF ⟨hbF, hcF⟩
  rw [← he u huS, ← he v hvS]
  simpa only [coexistSetOrder, if_neg hcb, if_neg hbc'] using horders u v huv huvmono hOld

end Laminar
