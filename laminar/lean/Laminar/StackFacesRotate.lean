/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFacesAffine

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

/-- Move a nonnegative form to the first label encountered in a chosen direction. -/
lemma stackFaces_rotate_step (X : Config n k) (S : Finset (Fin n))
    (g f : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hn : ∀ a ∈ S, 0 ≤ g (X a))
    (hfz : ∀ a ∈ S, g (X a) = 0 → f (X a) = 0)
    {q r : Fin n} (hq : q ∈ S) (hr : r ∈ S) (hfq : f (X q) = 1) (hfr : f (X r) = -1)
    (y : Fin k → ℝ) (hfy : f y ≤ 0) :
    ∃ h : (Fin k → ℝ) →ᵃ[ℝ] ℝ, h ≠ 0 ∧ (∀ a ∈ S, 0 ≤ h (X a)) ∧
      (∀ a ∈ S, g (X a) = 0 → h (X a) = 0) ∧
      (∃ a ∈ S, g (X a) ≠ 0 ∧ h (X a) = 0) ∧ h y ≤ g y := by
  classical
  let M := S.filter fun a => f (X a) < 0
  have hrM : r ∈ M := Finset.mem_filter.mpr ⟨hr, by rw [hfr]; norm_num⟩
  obtain ⟨a, haM, hmin⟩ := Finset.exists_min_image M (fun b => g (X b) / -f (X b)) ⟨r, hrM⟩
  obtain ⟨haS, hfa⟩ := Finset.mem_filter.mp haM
  have hga : 0 < g (X a) := lt_of_le_of_ne (hn a haS) (by
    intro he; have := hfz a haS he.symm; linarith)
  let t := g (X a) / -f (X a)
  have ht : 0 < t := div_pos hga (neg_pos.mpr hfa)
  let h := g + t • f
  have hha : h (X a) = 0 := by
    change g (X a) + (g (X a) / -f (X a)) * f (X a) = 0
    field_simp [hfa.ne]
    <;> ring
  have hhq : 0 < h (X q) := by
    change 0 < g (X q) + t * f (X q)
    rw [hfq, mul_one]
    linarith [hn q hq]
  refine ⟨h, (fun he => by simpa [he] using hhq), ?_, ?_, ⟨a, haS, hga.ne', hha⟩, ?_⟩
  · intro b hb
    change 0 ≤ g (X b) + t * f (X b)
    by_cases hfb : f (X b) < 0
    · have hh := (le_div_iff₀ (neg_pos.mpr hfb)).mp
        (hmin b (Finset.mem_filter.mpr ⟨hb, hfb⟩))
      dsimp only [t] at *
      nlinarith
    · exact add_nonneg (hn b hb) (mul_nonneg ht.le (le_of_not_gt hfb))
  · intro b hb hbz
    change g (X b) + t * f (X b) = 0
    rw [hbz, hfz b hb hbz]; ring
  · change g y + t * f y ≤ g y
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hfy)

/-- If fewer than `k` labels are zero, rotate while retaining them and decreasing a chosen value. -/
lemma stackFaces_rotate (X : Config n k) (hgp : GeneralPosition X) (S : Finset (Fin n))
    (hc : k + 1 ≤ S.card) (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hn : ∀ a ∈ S, 0 ≤ g (X a))
    (hzcard : (S.filter fun a => g (X a) = 0).card < k) (y : Fin k → ℝ) :
    ∃ h : (Fin k → ℝ) →ᵃ[ℝ] ℝ, h ≠ 0 ∧ (∀ a ∈ S, 0 ≤ h (X a)) ∧
      (∀ a ∈ S, g (X a) = 0 → h (X a) = 0) ∧
      (∃ a ∈ S, g (X a) ≠ 0 ∧ h (X a) = 0) ∧ h y ≤ g y := by
  classical
  let Z := S.filter fun a => g (X a) = 0
  obtain ⟨q, hqS, hqZ⟩ : ∃ q ∈ S, q ∉ Z := by
    by_contra! h
    have := Finset.card_le_card h
    change S.card ≤ (S.filter fun a => g (X a) = 0).card at this
    omega
  obtain ⟨r, hrS, hrZ⟩ : ∃ r ∈ S, r ∉ insert q Z := by
    by_contra! h
    have hh := Finset.card_le_card h
    rw [Finset.card_insert_of_notMem hqZ] at hh
    change S.card ≤ (S.filter fun a => g (X a) = 0).card + 1 at hh
    omega
  have hrq : r ≠ q := fun he => hrZ (he ▸ Finset.mem_insert_self _ _)
  have hrZ' : r ∉ Z := fun he => hrZ (Finset.mem_insert_of_mem he)
  let T := insert q (insert r Z)
  have hTc : T.card ≤ k + 1 := by
    simp only [T, Finset.card_insert_of_notMem hrZ',
      Finset.card_insert_of_notMem (show q ∉ insert r Z by simp [hqZ, hrq.symm])]
    change (S.filter fun a => g (X a) = 0).card + 1 + 1 ≤ k + 1
    omega
  obtain ⟨f, hf⟩ := stackFaces_interpolate X hgp hTc
    (fun a => if a = q then (1 : ℝ) else if a = r then -1 else 0)
  have hfq : f (X q) = 1 := by simpa using hf q (Finset.mem_insert_self _ _)
  have hfr : f (X r) = -1 := by simpa [hrq] using hf r (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hfz : ∀ a ∈ S, g (X a) = 0 → f (X a) = 0 := by
    intro a ha haz
    have haZ : a ∈ Z := Finset.mem_filter.mpr ⟨ha, haz⟩
    have haq : a ≠ q := fun he => hqZ (he ▸ haZ)
    have har : a ≠ r := fun he => hrZ' (he ▸ haZ)
    simpa [haq, har] using hf a (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haZ))
  by_cases hfy : f y ≤ 0
  · exact stackFaces_rotate_step X S g f hn hfz hqS hrS hfq hfr y hfy
  · apply stackFaces_rotate_step X S g (-f) hn ?_ hrS hqS ?_ ?_ y ?_
    · intro a ha hz; change -f (X a) = 0; rw [hfz a ha hz, neg_zero]
    · change -f (X r) = 1; rw [hfr]; norm_num
    · change -f (X q) = -1; rw [hfq]
    · change -f y ≤ 0; linarith

end Laminar
