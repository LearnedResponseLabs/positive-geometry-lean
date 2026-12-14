/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourChangeWords

noncomputable section
namespace Laminar

/-- Start with the four labels, then replace the specified slot by the next unused label. -/
def colourWordSlot (n : ℕ) (hn : 4 ≤ n) (v : ℕ → Fin 4) : ℕ → Fin 4 → Fin n
  | 0, k => ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
  | i + 1, k => if h : i + 4 < n ∧ k = v i then ⟨i + 4, h.1⟩
    else colourWordSlot n hn v i k

def colourWordType (v : ℕ → Fin 4) {n : ℕ} (a : Fin n) : Fin 4 :=
  if h : a.val < 4 then ⟨a.val, h⟩ else v (a.val - 4)

lemma colourWordSlot_bound {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4) (i : ℕ) (k : Fin 4) :
    (colourWordSlot n hn v i k).val < i + 4 := by
  induction i with
  | zero => exact k.isLt
  | succ i ih =>
    simp only [colourWordSlot]
    split
    · dsimp; omega
    · omega

lemma colourWordSlot_typed {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4) (i : ℕ) (k : Fin 4) :
    colourWordType v (colourWordSlot n hn v i k) = k := by
  induction i with
  | zero => simp [colourWordSlot, colourWordType, k.isLt]
  | succ i ih =>
    simp only [colourWordSlot]
    split
    next h => simp [colourWordType, h.2]
    next h => exact ih

lemma colourWordSlot_injective {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4) (i : ℕ) :
    Function.Injective (colourWordSlot n hn v i) := by
  intro k l he
  simpa only [colourWordSlot_typed] using congrArg (colourWordType v) he

lemma colourWordSlot_monotone {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4) (k : Fin 4) :
    Monotone (fun i => (colourWordSlot n hn v i k).val) := by
  apply monotone_nat_of_le_succ
  intro i
  have hb := colourWordSlot_bound hn v i k
  simp only [colourWordSlot]
  split
  · dsimp; omega
  · exact le_rfl

lemma colourWordSlot_convex {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4) (t : ℕ) (k : Fin 4) :
    ColourSequenceConvex t (fun i => colourWordSlot n hn v i k) := by
  intro i j l hij hjl _ he
  apply Fin.ext
  have h1 := colourWordSlot_monotone hn v k hij
  have h2 := colourWordSlot_monotone hn v k hjl
  have h3 := congrArg Fin.val he
  dsimp at h1 h2 h3 ⊢
  omega

lemma colourWordSlot_step {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4)
    (i : ℕ) (hi : i + 4 < n) (k : Fin 4) :
    colourWordSlot n hn v i k = colourWordSlot n hn v (i + 1) k ↔ k ≠ v i := by
  constructor
  · intro he hk
    subst k
    have hb := colourWordSlot_bound hn v i (v i)
    have he' : (colourWordSlot n hn v i (v i)).val = i + 4 := by
      simpa [colourWordSlot, hi] using congrArg Fin.val he
    omega
  · intro hk
    simp [colourWordSlot, hk]

lemma colourWordSlot_fresh {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4)
    (i : ℕ) (hi : i + 4 < n) :
    colourWordSlot n hn v (i + 1) (v i) = ⟨i + 4, hi⟩ := by
  simp [colourWordSlot, hi]

def colourWordTile (n : ℕ) (hn : 4 ≤ n) (v : ℕ → Fin 4) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.image (colourWordSlot n hn v i)

lemma colourWordTile_card {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4) (i : ℕ) :
    (colourWordTile n hn v i).card = 4 := by
  rw [colourWordTile, Finset.card_image_of_injective _ (colourWordSlot_injective hn v i)]
  simp

lemma colourWordTile_bound {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4) (i : ℕ)
    {a : Fin n} (ha : a ∈ colourWordTile n hn v i) : a.val < i + 4 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  exact colourWordSlot_bound hn v i k

lemma colourWordTile_step {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4)
    (i : ℕ) (hi : i + 4 < n) :
    colourWordTile n hn v (i + 1) =
      insert ⟨i + 4, hi⟩ ((colourWordTile n hn v i).erase (colourWordSlot n hn v i (v i))) := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    by_cases hk : k = v i
    · subst k
      rw [colourWordSlot_fresh hn v i hi]
      exact Finset.mem_insert_self _ _
    · have he := (colourWordSlot_step hn v i hi k).mpr hk
      rw [← he]
      apply Finset.mem_insert_of_mem
      exact Finset.mem_erase.mpr ⟨fun h => hk (colourWordSlot_injective hn v i h),
        Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
  · intro ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_image.mpr ⟨v i, Finset.mem_univ _, colourWordSlot_fresh hn v i hi⟩
    · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
      have hk : k ≠ v i := fun he => hne (congrArg (colourWordSlot n hn v i) he)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _,
        ((colourWordSlot_step hn v i hi k).mpr hk).symm⟩

def colourWordSupport (n i : ℕ) : Finset (Fin n) := Finset.univ.filter (fun a => a.val < i + 4)

def colourWordFill (n : ℕ) (hn : 4 ≤ n) (v : ℕ → Fin 4) (i : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.range (i + 1)).image (colourWordTile n hn v)

lemma colourWordSupport_step {n i : ℕ} (hi : i + 4 < n) :
    colourWordSupport n (i + 1) = insert ⟨i + 4, hi⟩ (colourWordSupport n i) := by
  ext a
  simp only [colourWordSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Fin.ext_iff]
  omega

lemma colourWordFill_step {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4) (i : ℕ) :
    colourWordFill n hn v (i + 1) = insert (colourWordTile n hn v (i + 1))
      (colourWordFill n hn v i) := by
  simp [colourWordFill, Finset.range_add_one]

lemma colourWordSupport_zero {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4) :
    colourWordSupport n 0 = colourWordTile n hn v 0 := by
  ext a
  constructor
  · intro ha
    have ha4 : a.val < 4 := (Finset.mem_filter.mp ha).2
    exact Finset.mem_image.mpr ⟨⟨a.val, ha4⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, colourWordTile_bound hn v 0 ha⟩

lemma colourWordFace_unique {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4)
    (i : ℕ) (hi : i + 4 < n)
    (hv : ∀ j, j + 1 ≤ i → v j ≠ v (j + 1)) :
    ∃! T, T ∈ colourWordFill n hn v i ∧
      (colourWordTile n hn v i).erase (colourWordSlot n hn v i (v i)) ⊆ T := by
  classical
  refine ⟨colourWordTile n hn v i, ⟨?_, Finset.erase_subset _ _⟩, ?_⟩
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  · intro T hT
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hT.1
    have hrle : r ≤ i := by simpa using Finset.mem_range.mp hr
    by_cases he : r = i
    · rw [he]
    cases i with
    | zero => omega
    | succ j =>
      have hj : j + 4 < n := by omega
      let a : Fin n := ⟨j + 4, hj⟩
      have ha : a ∈ (colourWordTile n hn v (j + 1)).erase
          (colourWordSlot n hn v (j + 1) (v (j + 1))) := by
        apply Finset.mem_erase.mpr
        constructor
        · intro heq
          have hfresh := colourWordSlot_fresh hn v j hj
          have htypes := congrArg (colourWordType v) (hfresh.trans heq)
          apply hv j le_rfl
          simpa only [colourWordSlot_typed] using htypes
        · exact Finset.mem_image.mpr ⟨v j, Finset.mem_univ _, colourWordSlot_fresh hn v j hj⟩
      have hb := colourWordTile_bound hn v r (hT.2 ha)
      change j + 4 < r + 4 at hb
      omega

/-- Every sequence of distinct consecutive changed types builds an abstract stacked fill. -/
theorem colourWordFill_stacked {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4)
    (i : ℕ) (hi : i + 4 ≤ n)
    (hv : ∀ j, j + 1 < i → v j ≠ v (j + 1)) :
    TetStack (colourWordSupport n i) (colourWordFill n hn v i) := by
  classical
  induction i with
  | zero =>
    rw [colourWordSupport_zero hn v]
    have he : colourWordFill n hn v 0 = {colourWordTile n hn v 0} := by
      simp [colourWordFill]
    rw [he]
    exact TetStack.tile (colourWordTile_card hn v 0)
  | succ i ih =>
    have hi' : i + 4 < n := by omega
    rw [colourWordSupport_step hi', colourWordFill_step, colourWordTile_step hn v i hi']
    apply TetStack.stack (ih (by omega) (fun j hj => hv j (by omega)))
    · simp [colourWordSupport]
    · have hm : colourWordSlot n hn v i (v i) ∈ colourWordTile n hn v i :=
        Finset.mem_image.mpr ⟨v i, Finset.mem_univ _, rfl⟩
      rw [Finset.card_erase_of_mem hm,
        colourWordTile_card]
    · exact colourWordFace_unique hn v i hi' (fun j hj => hv j (by omega))

def colourWordSlots (n : ℕ) (hn : 4 ≤ n) (v : ℕ → Fin 4) : ColourSlots n (n - 3) where
  slot := colourWordSlot n hn v
  type := colourWordType v
  typed i _ k := colourWordSlot_typed hn v i k
  covers a := by
    by_cases ha : a.val < 4
    · exact ⟨0, by omega, ⟨a.val, ha⟩, Fin.ext rfl⟩
    · have hbound : a.val - 4 + 4 < n := by omega
      refine ⟨a.val - 4 + 1, by omega, v (a.val - 4), ?_⟩
      rw [colourWordSlot_fresh hn v (a.val - 4) hbound]
      apply Fin.ext
      dsimp
      omega
  convex k := colourWordSlot_convex hn v (n - 3) k

theorem colourWordSlots_stacked {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4)
    (hv : ∀ j, j + 5 < n → v j ≠ v (j + 1)) :
    TetStack Finset.univ (colourWordSlots n hn v).tiles := by
  have h := colourWordFill_stacked hn v (n - 4) (by omega)
    (fun j hj => hv j (by omega))
  have hs : colourWordSupport n (n - 4) = Finset.univ := by
    ext a
    simp only [colourWordSupport, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have ht : colourWordFill n hn v (n - 4) = (colourWordSlots n hn v).tiles := by
    unfold colourWordFill ColourSlots.tiles colourWordSlots colourWordTile
    congr 2
    omega
  rwa [hs, ht] at h

end Laminar
