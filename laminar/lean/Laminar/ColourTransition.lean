/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourFrame
import Laminar.ColourIncidence
import Laminar.ColourIntervals

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma TetStack.triple_inter_card {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {U V W : Finset (Fin n)} (hU : U ∈ K) (hV : V ∈ K) (hW : W ∈ K)
    (hUV : U ≠ V) (hUW : U ≠ W) (hVW : V ≠ W)
    (hleft : (U ∩ V).card = 3) (hright : (V ∩ W).card = 3) :
    (U ∩ V ∩ W).card = 2 := by
  classical
  have hne : U ∩ V ≠ V ∩ W := by
    intro he
    have hsub : ({U, V, W} : Finset (Finset (Fin n))) ⊆ K.filter (fun T => U ∩ V ⊆ T) := by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hU, Finset.inter_subset_left⟩
      · exact Finset.mem_filter.mpr ⟨hV, Finset.inter_subset_right⟩
      · exact Finset.mem_filter.mpr ⟨hW, he.symm ▸ Finset.inter_subset_right⟩
    have hc := Finset.card_le_card hsub
    have hb := h.face_multiplicity hleft
    have hec : ({U, V, W} : Finset (Finset (Fin n))).card = 3 := by simp [hUV, hUW, hVW]
    rw [hec] at hc
    omega
  have hsum := Finset.card_union_add_card_inter (U ∩ V) (V ∩ W)
  have hbound : ((U ∩ V) ∪ (V ∩ W)).card ≤ 4 := by
    calc
      _ ≤ V.card := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left)
      _ = 4 := h.tile_card V hV
  have hi : ((U ∩ V) ∩ (V ∩ W)).card ≤ 3 := by
    calc
      _ ≤ (U ∩ V).card := Finset.card_le_card Finset.inter_subset_left
      _ = 3 := hleft
  have hi_ne : ((U ∩ V) ∩ (V ∩ W)).card ≠ 3 := by
    intro he
    have heF : (U ∩ V) ∩ (V ∩ W) = U ∩ V :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hFG : U ∩ V ⊆ V ∩ W := heF ▸ Finset.inter_subset_right
    exact hne (Finset.eq_of_subset_of_card_le hFG (by omega))
  have heI : (U ∩ V) ∩ (V ∩ W) = U ∩ V ∩ W := by ext a; simp
  rw [hleft, hright, heI] at hsum
  rw [heI] at hi hi_ne
  omega

/-- Adjacent tetrahedra exchange vertices of the same type. -/
lemma ColourFrame.exchanged_type {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (_h : TetStack S K) {f : Fin n → Fin 4} (hf : ColourFrame K f)
    {T U : Finset (Fin n)} (hT : T ∈ K) (hU : U ∈ K)
    (hI : (T ∩ U).card = 3) {a b : Fin n}
    (ha : a ∈ T) (haU : a ∉ U) (hb : b ∈ U) (hbT : b ∉ T) : f a = f b := by
  classical
  let I := (T ∩ U).image f
  have hcard : I.card = 3 := by
    rw [Finset.card_image_of_injOn ((hf T hT).mono (Finset.inter_subset_left)), hI]
  have hcompl : Iᶜ.card = 1 := by simp [Finset.card_compl, hcard]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcompl
  have hai : f a ∈ Iᶜ := by
    apply Finset.mem_compl.mpr
    intro hm
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hm
    have hxa := hf T hT (Finset.mem_inter.mp hx).1 ha he
    exact haU (hxa ▸ (Finset.mem_inter.mp hx).2)
  have hbi : f b ∈ Iᶜ := by
    apply Finset.mem_compl.mpr
    intro hm
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hm
    have hxb := hf U hU (Finset.mem_inter.mp hx).2 hb he
    exact hbT (hxb ▸ (Finset.mem_inter.mp hx).1)
  rw [hi] at hai hbi
  exact (Finset.mem_singleton.mp hai).trans (Finset.mem_singleton.mp hbi).symm

/-- The nonzero two-bit difference, numbered from zero. Equal inputs are unused. -/
def colourTypeLetter (a b : Fin 4) : Fin 3 :=
  ⟨Nat.xor a.val b.val - 1,
    (by decide : ∀ a b : Fin 4, Nat.xor a.val b.val - 1 < 3) a b⟩

def colourTypeColour (k : Fin 3) (a : Fin 4) : Bool :=
  decide (a = 0 ∨ a = k.succ)

lemma colourTypeLetter_symmetric (a b : Fin 4) :
    colourTypeLetter a b = colourTypeLetter b a :=
  (by decide : ∀ a b : Fin 4, colourTypeLetter a b = colourTypeLetter b a) a b

lemma colourTypeColour_card (k : Fin 3) :
    ((Finset.univ : Finset (Fin 4)).filter fun a => colourTypeColour k a = true).card = 2 :=
  (by decide : ∀ k : Fin 3,
    ((Finset.univ : Finset (Fin 4)).filter fun a => colourTypeColour k a = true).card = 2) k

lemma colourTypeLetter_mono (k : Fin 3) (a b : Fin 4) (hab : a ≠ b) :
    colourTypeColour k a = colourTypeColour k b ↔ colourTypeLetter a b = k :=
  (by decide : ∀ (k : Fin 3) (a b : Fin 4), a ≠ b →
    (colourTypeColour k a = colourTypeColour k b ↔ colourTypeLetter a b = k)) k a b hab

lemma colourTypeLetter_complement (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    colourTypeLetter a b = colourTypeLetter c d :=
  (by decide : ∀ a b c d : Fin 4,
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) →
    colourTypeLetter a b = colourTypeLetter c d) a b c d ⟨hab, hac, had, hbc, hbd, hcd⟩

lemma colourTypeLetter_permute (σ : Equiv.Perm (Fin 4)) :
    ∃ ρ : Equiv.Perm (Fin 3), ∀ a b : Fin 4, a ≠ b →
      ρ (colourTypeLetter a b) = colourTypeLetter (σ a) (σ b) := by
  exact (by decide : ∀ σ : Equiv.Perm (Fin 4),
    ∃ ρ : Equiv.Perm (Fin 3), ∀ a b : Fin 4, a ≠ b →
      ρ (colourTypeLetter a b) = colourTypeLetter (σ a) (σ b)) σ

lemma colourTypeLetter_lift (ρ : Equiv.Perm (Fin 3)) (a b : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), σ a = b ∧ ∀ i j : Fin 4, i ≠ j →
      ρ (colourTypeLetter i j) = colourTypeLetter (σ i) (σ j) := by
  exact (by decide : ∀ (ρ : Equiv.Perm (Fin 3)) (a b : Fin 4),
    ∃ σ : Equiv.Perm (Fin 4), σ a = b ∧ ∀ i j : Fin 4, i ≠ j →
      ρ (colourTypeLetter i j) = colourTypeLetter (σ i) (σ j)) ρ a b

lemma ColourFrame.type_balanced {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {f : Fin n → Fin 4} (hf : ColourFrame K f) (k : Fin 3) :
    Balanced K (fun a => colourTypeColour k (f a)) := by
  classical
  have hh := hf.partition h (Finset.univ.filter fun i => colourTypeColour k i = true)
    (colourTypeColour_card k)
  simpa using hh

lemma colourTypeColour_complete (Q : Finset (Fin 4)) (hQ : Q.card = 2) :
    ∃ k : Fin 3, (∀ i : Fin 4, decide (i ∈ Q) = colourTypeColour k i) ∨
      (∀ i : Fin 4, decide (i ∈ Q) = !(colourTypeColour k i)) := by
  exact (by decide : ∀ Q : Finset (Fin 4), Q.card = 2 →
    ∃ k : Fin 3, (∀ i : Fin 4, decide (i ∈ Q) = colourTypeColour k i) ∨
      (∀ i : Fin 4, decide (i ∈ Q) = !(colourTypeColour k i))) Q hQ

lemma Balanced.frame_type {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {f : Fin n → Fin 4} (hf : ColourFrame K f)
    {c : Fin n → Bool} (hc : Balanced K c) :
    ∃ k : Fin 3, (∀ a ∈ S, c a = colourTypeColour k (f a)) ∨
      (∀ a ∈ S, c a = !(colourTypeColour k (f a))) := by
  obtain ⟨Q, hQ, he⟩ := hc.frame_partition h hf
  obtain ⟨k, hk | hk⟩ := colourTypeColour_complete Q hQ
  · exact ⟨k, Or.inl (fun a ha => (he a ha).trans (hk (f a)))⟩
  · exact ⟨k, Or.inr (fun a ha => (he a ha).trans (hk (f a)))⟩

lemma ColourFrame.thin_iff_avoid_letter {S A B : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (o : ColourOrder S K A B) {f : Fin n → Fin 4} (hf : ColourFrame K f) (k : Fin 3) :
    Thin K (fun a => colourTypeColour k (f a)) ↔
      ∀ left (U V W : Finset (Fin n)) right, o.tiles = left ++ U :: V :: W :: right →
        ∀ a b, a ≠ b → a ∈ U ∩ V ∩ W → b ∈ U ∩ V ∩ W → colourTypeLetter (f a) (f b) ≠ k := by
  classical
  have hmem : ∀ left U V W right, o.tiles = left ++ U :: V :: W :: right → V ∈ K := by
    intro left U V W right he
    have hm : V ∈ o.tiles := by simp [he]
    exact o.cover ▸ List.mem_toFinset.mpr hm
  constructor
  · intro ht left U V W right he a b hab ha hb hk
    have haV := (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).2
    have hbV := (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).2
    have hfab : f a ≠ f b := fun heq => hab (hf V (hmem left U V W right he) haV hbV heq)
    have hm := (colourTypeLetter_mono k (f a) (f b) hfab).mpr hk
    apply ht.no_triple o he hab hm
    simp only [Finset.mem_inter] at ha hb
    exact ⟨ha.1.1, hb.1.1, ha.1.2, hb.1.2, ha.2, hb.2⟩
  · intro havoid
    apply o.thin_of_triples
    intro left U V W right he a b hab hm hboth
    have hfab : f a ≠ f b := fun heq =>
      hab (hf V (hmem left U V W right he) hboth.2.2.1 hboth.2.2.2.1 heq)
    apply havoid left U V W right he a b hab
      (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hboth.1, hboth.2.2.1⟩, hboth.2.2.2.2.1⟩)
      (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hboth.2.1, hboth.2.2.2.1⟩, hboth.2.2.2.2.2⟩)
    exact (colourTypeLetter_mono k (f a) (f b) hfab).mp hm

end Laminar
