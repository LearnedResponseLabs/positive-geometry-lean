/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistOrder

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

def CoexistSeparates (X : Config n 3) (S : Finset (Fin n)) (c : Fin n → Bool)
    (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) : Prop :=
  ∀ i ∈ S, (c i = true → 0 < g (X i)) ∧ (c i = false → g (X i) < 0)

def CoexistData (S : Finset (Fin n)) (K : Finset (Finset (Fin n)))
    (c₁ c₂ : Fin n → Bool) (R : Fin n → Fin n → Prop) : Prop :=
  ∃ (X : Config n 3) (g₁ g₂ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ),
    GeneralPosition X ∧ Stacking X S K ∧ CoexistSeparates X S c₁ g₁ ∧
      CoexistSeparates X S c₂ g₂ ∧ CoexistOrdersMatch K c₁ c₂ X g₁ g₂ R

/-- Independent orders on the two opposite edges of the first tile, obtained by
affine interpolation with absolute first values one and second values one or two. -/
lemma coexist_tile_data {T : Finset (Fin n)} (hT : T.card = 4)
    {c₁ c₂ : Fin n → Bool}
    (h₁ : (T.filter fun i => c₁ i = true).card = 2)
    (h₂ : (T.filter fun i => c₂ i = true).card = 2)
    (h₃ : (T.filter fun i => (c₁ i ^^ c₂ i) = true).card = 2)
    {R : Fin n → Fin n → Prop} (hR : CoexistOrder R) : CoexistData T {T} c₁ c₂ R := by
  let partner (i : Fin n) := Classical.choose (coexist_pair_exists hT h₁ h₂ h₃ (!c₁ i) (!c₂ i))
  have hp (i : Fin n) : partner i ∈ T ∧ c₁ (partner i) = !c₁ i ∧ c₂ (partner i) = !c₂ i :=
    Classical.choose_spec (coexist_pair_exists hT h₁ h₂ h₃ (!c₁ i) (!c₂ i))
  let r (i : Fin n) : ℝ := if R i (partner i) then 1 else 2
  have hr (i : Fin n) : 0 < r i := by dsimp [r]; split <;> norm_num
  obtain ⟨X, hgp⟩ := realize_exists_gp n
  obtain ⟨g₁, hg₁⟩ := stackFaces_interpolate X hgp (by omega : T.card ≤ 3 + 1)
    (fun i => if c₁ i then (1 : ℝ) else -1)
  obtain ⟨g₂, hg₂⟩ := stackFaces_interpolate X hgp (by omega : T.card ≤ 3 + 1)
    (fun i => if c₂ i then r i else -r i)
  have hsep₁ : CoexistSeparates X T c₁ g₁ := by
    intro i hi
    constructor <;> intro he <;> rw [hg₁ i hi, he] <;> norm_num
  have hsep₂ : CoexistSeparates X T c₂ g₂ := by
    intro i hi
    constructor <;> intro he <;> rw [hg₂ i hi, he] <;> simpa using hr i
  have habs₁ (i : Fin n) (hi : i ∈ T) : |g₁ (X i)| = 1 := by
    rw [hg₁ i hi]
    cases c₁ i <;> norm_num
  have habs₂ (i : Fin n) (hi : i ∈ T) : |g₂ (X i)| = r i := by
    rw [hg₂ i hi]
    cases c₂ i <;> simp [abs_of_pos (hr i)]
  refine ⟨X, g₁, g₂, hgp, Stacking.simplex hT, hsep₁, hsep₂, ?_⟩
  intro a b hab he hcount
  obtain ⟨U, hU⟩ := Finset.card_pos.mp
    (show 0 < (({T} : Finset (Finset (Fin n))).filter fun U => a ∈ U ∧ b ∈ U).card by omega)
  obtain ⟨hUT, ha, hb⟩ := Finset.mem_filter.mp hU
  have hUT' := Finset.mem_singleton.mp hUT
  subst U
  have hp_eq {a b : Fin n} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
      (he : (c₁ a ^^ c₂ a) = (c₁ b ^^ c₂ b)) : partner a = b := by
    obtain ⟨hne₁, hne₂⟩ := coexist_xor_edge_mixed hT h₁ h₂ h₃ ha hb hab he
    apply coexist_pair_injective hT h₁ h₂ h₃ (hp a).1 hb
    · rw [(hp a).2.1]
      cases ha' : c₁ a <;> cases hb' : c₁ b <;> simp_all
    · rw [(hp a).2.2]
      cases ha' : c₂ a <;> cases hb' : c₂ b <;> simp_all
  have hpa := hp_eq ha hb hab he
  have hpb := hp_eq hb ha hab.symm he.symm
  dsimp only [coexistRatioDiff]
  rw [habs₁ a ha, habs₁ b hb, habs₂ a ha, habs₂ b hb]
  simp only [one_mul, mul_one, r, hpa, hpb]
  by_cases habR : R a b
  · have hbaR : ¬ R b a := (hR a b hab).mp habR
    simp [habR, hbaR]
  · have hbaR : R b a := (hR b a hab.symm).mpr habR
    simp [habR, hbaR]

end Laminar
