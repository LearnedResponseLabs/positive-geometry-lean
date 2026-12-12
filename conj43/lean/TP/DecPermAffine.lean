/- Apache-2.0. Item 6 (stretch): bounded affine permutations (Knutson–Lam–Speyer;
   Galashin, arXiv:2102.13339, §2.1) are in bijection with decorated permutations:
   `π(i) ≡ f(i) mod n`, `f(i) = i + n` is a white and `f(i) = i` a black fixed point. -/
import TP.DecPerm

namespace TP

variable {n : ℕ}

/-! ### Integer helpers -/

theorem int_emod_eq_of_bounds {x m c : ℤ} (h1 : 0 ≤ x - c * m) (h2 : x - c * m < m) :
    x % m = x - c * m := by
  have : x = (x - c * m) + c * m := by ring
  rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h1 h2]
  ring

theorem int_decomp (z : ℤ) (m : ℕ) : z = z % (m : ℤ) + (m : ℤ) * (z / (m : ℤ)) := by
  exact (Int.emod_add_mul_ediv z (m : ℤ)).symm

theorem int_emod_bounds (z : ℤ) {m : ℕ} (hm : 0 < m) :
    0 ≤ z % (m : ℤ) ∧ z % (m : ℤ) < m :=
  ⟨Int.emod_nonneg _ (by exact_mod_cast hm.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hm)⟩

/-! ### Bounded affine permutations -/

theorem BddAffPerm.ext' {g g' : BddAffPerm n} (h : g.f = g'.f) : g = g' :=
  PaperLib.BoundedAffinePerm.ext fun i => congrFun h i

theorem BddAffPerm.periodic_mul (g : BddAffPerm n) (j q : ℤ) :
    g.f (j + q * n) = g.f j + q * n := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    have := g.periodic (j + q * n)
    rw [show j + ((q : ℤ) + 1) * n = j + q * n + n by ring, this, ih]
    ring
  | pred q ih =>
    have := g.periodic (j + (-(q : ℤ) - 1) * n)
    rw [show j + (-(q : ℤ) - 1) * n + n = j + -(q : ℤ) * n by ring, ih] at this
    linarith

theorem BddAffPerm.val_toFun (g : BddAffPerm n) (i : Fin n) :
    ((g.toFun i : ℕ) : ℤ) = g.f ((i : ℕ) : ℤ) % n := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have := (int_emod_bounds (g.f ((i : ℕ) : ℤ)) hn).1
  unfold BddAffPerm.toFun
  simp only
  omega

theorem BddAffPerm.toFun_injective (g : BddAffPerm n) : Function.Injective g.toFun := by
  intro i j hij
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have h1 := g.val_toFun i
  have h2 := g.val_toFun j
  rw [hij] at h1
  have hmod : (g.f ((i : ℕ) : ℤ) - g.f ((j : ℕ) : ℤ)) % n = 0 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (h1.symm.trans h2)
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero hmod
  have hf : g.f ((i : ℕ) : ℤ) = g.f (((j : ℕ) : ℤ) + c * n) := by
    rw [g.periodic_mul]; linarith
  have hij' := g.bijective.1 hf
  have hi := i.isLt
  have hj := j.isLt
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · have : c * (n : ℤ) ≤ -(n : ℤ) := by nlinarith
      omega
    · exact h
    · have : (n : ℤ) ≤ c * (n : ℤ) := by nlinarith
      omega
  rw [hc0] at hij'
  apply Fin.ext
  simp at hij'
  exact_mod_cast hij'

/-- The decorated permutation of a bounded affine permutation.
Stage C4a of the PaperLib rebase: PaperLib's `(DecoratedPerm.equivBoundedAffinePerm n).symm g`;
`BddAffPerm.decPerm_perm` and `BddAffPerm.decPerm_white` give the earlier body's two fields. -/
noncomputable def BddAffPerm.decPerm (g : BddAffPerm n) : DecPerm n :=
  (PaperLib.Matroid.DecoratedPerm.equivBoundedAffinePerm n).symm g

/-! ### The affine lift of a decorated permutation -/

theorem DecPerm.windowLift_bounds (π : DecPerm n) (i : Fin n) :
    ((i : ℕ) : ℤ) ≤ π.windowLift i ∧ π.windowLift i ≤ ((i : ℕ) : ℤ) + n := by
  have h1 := (π.perm i).isLt
  have h2 := i.isLt
  unfold DecPerm.windowLift
  split_ifs <;> omega

theorem DecPerm.windowLift_emod (π : DecPerm n) (i : Fin n) :
    π.windowLift i % n = ((π.perm i : ℕ) : ℤ) := by
  have h1 := (π.perm i).isLt
  have h2 := i.isLt
  unfold DecPerm.windowLift
  split_ifs with ha hb hc
  · exact int_emod_eq_of_bounds (c := 0) (by omega) (by omega) |>.trans (by ring)
  · rw [int_emod_eq_of_bounds (c := 1) (by omega) (by omega)]; ring
  · have : (π.perm i : ℕ) = i := by omega
    rw [int_emod_eq_of_bounds (c := 1) (by omega) (by omega), this]; ring
  · have : (π.perm i : ℕ) = i := by omega
    rw [int_emod_eq_of_bounds (c := 0) (by omega) (by omega), this]; ring

/-- The affine lift: the window values extended by `f(z + n) = f(z) + n`.
Stage C4a of the PaperLib rebase: PaperLib's `DecoratedPerm.equivBoundedAffinePerm n π`;
`DecPerm.affine_eq_old_body` is the earlier body. -/
noncomputable def DecPerm.affine (π : DecPerm n) (z : ℤ) : ℤ :=
  PaperLib.Matroid.DecoratedPerm.equivBoundedAffinePerm n π z

/-- PaperLib's private `equivBoundedAffinePerm_apply_fin` (`DecoratedPerm.lean` line 671), proved again
as stage A did (`TPBridge.equivBAP_apply_fin`), with PaperLib's private `window` written out. -/
theorem equivBoundedAffinePerm_apply_fin (σ : PaperLib.Matroid.DecoratedPerm n) (i : Fin n) :
    PaperLib.Matroid.DecoratedPerm.equivBoundedAffinePerm n σ ((i : ℕ) : ℤ) =
      if σ.toPerm i < i ∨ σ.col i = -1 then ((σ.toPerm i : ℕ) : ℤ) + n
      else ((σ.toPerm i : ℕ) : ℤ) := by
  have hn : n ≠ 0 := i.pos.ne'
  haveI : NeZero n := ⟨hn⟩
  simp [PaperLib.Matroid.DecoratedPerm.equivBoundedAffinePerm, hn]
  rfl

/-- The window values of PaperLib's affine lift are `windowLift` (stage A's `bridge_windowLift`). -/
theorem DecPerm.windowLift_eq_equiv (π : DecPerm n) (i : Fin n) :
    π.windowLift i = PaperLib.Matroid.DecoratedPerm.equivBoundedAffinePerm n π ((i : ℕ) : ℤ) := by
  rw [equivBoundedAffinePerm_apply_fin, DecPerm.windowLift]
  simp only [← DecPerm.mem_white, Fin.lt_def]
  symm
  by_cases h1 : (i : ℕ) < π.perm i
  · have hw : i ∉ π.white := fun hw => by rw [π.white_fixed i hw] at h1; omega
    have hn2 : ¬((π.perm i : ℕ) < i ∨ i ∈ π.white) := by
      rintro (h | h)
      · omega
      · exact hw h
    rw [if_neg hn2, if_pos h1]
  · by_cases h2 : (π.perm i : ℕ) < i
    · rw [if_pos (Or.inl h2), if_neg h1, if_pos h2]
    · have hfix : π.perm i = i := Fin.ext (by omega)
      rw [if_neg h1, if_neg h2]
      by_cases hw : i ∈ π.white
      · rw [if_pos (Or.inr hw), if_pos hw, hfix]
      · have hn2 : ¬((π.perm i : ℕ) < i ∨ i ∈ π.white) := by
          rintro (h | h)
          · omega
          · exact hw h
        rw [if_neg hn2, if_neg hw, hfix]

/-- The earlier body of `DecPerm.affine` (stage A's `bridge_affine`). -/
theorem DecPerm.affine_eq_old_body (π : DecPerm n) (z : ℤ) :
    π.affine z =
      if h : 0 < n then
        π.windowLift ⟨(z % (n : ℤ)).toNat, by
          have := int_emod_bounds z h
          omega⟩ + n * (z / n)
      else z := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [dif_neg (lt_irrefl 0)]
    have h1 := (PaperLib.Matroid.DecoratedPerm.equivBoundedAffinePerm 0 π).self_le_apply z
    have h2 := (PaperLib.Matroid.DecoratedPerm.equivBoundedAffinePerm 0 π).apply_le_add_nat z
    push_cast at h2
    unfold DecPerm.affine
    omega
  · rw [dif_pos hn]
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hr : ((z % (n : ℤ)).toNat : ℤ) = z % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
    have hz : z = (((z % (n : ℤ)).toNat : ℕ) : ℤ) + (z / n) * n := by
      rw [hr, mul_comm]; exact (Int.emod_add_mul_ediv z n).symm
    rw [DecPerm.windowLift_eq_equiv]
    unfold DecPerm.affine
    conv_lhs => rw [hz, PaperLib.BoundedAffinePerm.apply_add_mul]
    ring

theorem DecPerm.affine_eq (π : DecPerm n) (hn : 0 < n) (z : ℤ) (r : Fin n) (q : ℤ)
    (hz : z = ((r : ℕ) : ℤ) + n * q) : π.affine z = π.windowLift r + n * q := by
  rw [DecPerm.affine_eq_old_body, dif_pos hn]
  have hr := r.isLt
  have hmod : z % (n : ℤ) = ((r : ℕ) : ℤ) := by
    rw [hz, int_emod_eq_of_bounds (c := q) (by linarith) (by linarith)]; ring
  have hdiv : z / (n : ℤ) = q := by
    have := int_decomp z n
    rw [hmod] at this
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have : (n : ℤ) * (z / n) = n * q := by linarith
    exact mul_left_cancel₀ hn'.ne' this
  have hfin : (⟨(z % (n : ℤ)).toNat, by have := int_emod_bounds z hn; omega⟩ : Fin n) = r := by
    apply Fin.ext; simp only; rw [hmod]; simp
  rw [hfin, hdiv]

theorem DecPerm.affine_window (π : DecPerm n) (i : Fin n) :
    π.affine ((i : ℕ) : ℤ) = π.windowLift i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [π.affine_eq hn _ i 0 (by ring)]; ring

/-- Every integer is a window label plus a multiple of `n`. -/
theorem exists_window (hn : 0 < n) (z : ℤ) : ∃ (r : Fin n) (q : ℤ), z = ((r : ℕ) : ℤ) + n * q := by
  have hb := int_emod_bounds z hn
  refine ⟨⟨(z % (n : ℤ)).toNat, by omega⟩, z / n, ?_⟩
  simp only
  have := int_decomp z n
  rw [Int.toNat_of_nonneg hb.1]
  exact this

theorem DecPerm.affine_injective (π : DecPerm n) : Function.Injective π.affine := by
  intro z w h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp only [DecPerm.affine_eq_old_body] at h; rw [dif_neg (by omega), dif_neg (by omega)] at h; exact h
  obtain ⟨r, q, hz⟩ := exists_window hn z
  obtain ⟨s, p, hw⟩ := exists_window hn w
  rw [π.affine_eq hn z r q hz, π.affine_eq hn w s p hw] at h
  have hm1 := π.windowLift_emod r
  have hm2 := π.windowLift_emod s
  have e1 : (π.windowLift r + n * q) % n = ((π.perm r : ℕ) : ℤ) := by
    rw [Int.add_mul_emod_self_left, hm1]
  have e2 : (π.windowLift s + n * p) % n = ((π.perm s : ℕ) : ℤ) := by
    rw [Int.add_mul_emod_self_left, hm2]
  rw [h] at e1
  have hrs : r = s := by
    apply π.perm.injective
    apply Fin.ext
    have := e1.symm.trans e2
    exact_mod_cast this
  subst hrs
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have : (n : ℤ) * q = n * p := by linarith
  have := mul_left_cancel₀ hn'.ne' this
  rw [hz, hw, this]

theorem DecPerm.affine_surjective (π : DecPerm n) : Function.Surjective π.affine := by
  intro y
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine ⟨y, ?_⟩; rw [DecPerm.affine_eq_old_body, dif_neg (by omega)]
  obtain ⟨s, p, hy⟩ := exists_window hn y
  set t := π.perm⁻¹ s with ht
  have hpt : π.perm t = s := perm_apply_inv_self π.perm s
  have hm := π.windowLift_emod t
  rw [hpt] at hm
  -- windowLift t = s + n * c
  have hdec := int_decomp (π.windowLift t) n
  rw [hm] at hdec
  refine ⟨((t : ℕ) : ℤ) + n * (p - π.windowLift t / n), ?_⟩
  rw [π.affine_eq hn _ t _ rfl, hy]
  linarith

theorem DecPerm.affine_bounds (π : DecPerm n) (z : ℤ) : z ≤ π.affine z ∧ π.affine z ≤ z + n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [DecPerm.affine_eq_old_body, dif_neg (by omega)]; omega
  obtain ⟨r, q, hz⟩ := exists_window hn z
  rw [π.affine_eq hn z r q hz]
  have := π.windowLift_bounds r
  constructor <;> linarith [this.1, this.2]

theorem DecPerm.affine_periodic (π : DecPerm n) (z : ℤ) : π.affine (z + n) = π.affine z + n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp only [DecPerm.affine_eq_old_body]; rw [dif_neg (by omega), dif_neg (by omega)]
  obtain ⟨r, q, hz⟩ := exists_window hn z
  rw [π.affine_eq hn z r q hz, π.affine_eq hn (z + n) r (q + 1) (by rw [hz]; ring)]
  ring

/-- The bounded affine permutation of a decorated permutation.
Stage C4a of the PaperLib rebase: PaperLib's `DecoratedPerm.equivBoundedAffinePerm n π`, whose function
is `DecPerm.affine` (by definition). -/
noncomputable def DecPerm.toBddAffPerm (π : DecPerm n) : BddAffPerm n :=
  PaperLib.Matroid.DecoratedPerm.equivBoundedAffinePerm n π

/-! ### The two round trips -/

theorem BddAffPerm.windowLift_decPerm (g : BddAffPerm n) (i : Fin n) :
    g.decPerm.windowLift i = g.f ((i : ℕ) : ℤ) := by
  rw [DecPerm.windowLift_eq_equiv]
  exact congrFun (congrArg DFunLike.coe
    ((PaperLib.Matroid.DecoratedPerm.equivBoundedAffinePerm n).apply_symm_apply g)) _

/-- The permutation of `BddAffPerm.decPerm`: the earlier body's field `perm`
(`Equiv.ofBijective g.toFun _`). -/
theorem BddAffPerm.decPerm_perm (g : BddAffPerm n) (i : Fin n) :
    (g.decPerm.perm i : Fin n) = g.toFun i := by
  apply Fin.ext
  have h1 := g.decPerm.windowLift_emod i
  rw [g.windowLift_decPerm] at h1
  have h2 := g.val_toFun i
  exact_mod_cast h1.symm.trans h2.symm

/-- The white points of `BddAffPerm.decPerm`: the earlier body's field `white`. -/
theorem BddAffPerm.decPerm_white (g : BddAffPerm n) :
    g.decPerm.white = Finset.univ.filter fun i : Fin n => g.f ((i : ℕ) : ℤ) = ((i : ℕ) : ℤ) + n := by
  ext i
  rw [Finset.mem_filter, ← g.windowLift_decPerm]
  have hi := i.isLt
  have hp := (g.decPerm.perm i).isLt
  unfold DecPerm.windowLift
  constructor
  · intro hw
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [g.decPerm.white_fixed i hw, if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_pos hw]
  · rintro ⟨-, h⟩
    split_ifs at h with ha hb hc
    · omega
    · omega
    · exact hc
    · omega

theorem BddAffPerm.toBddAffPerm_decPerm (g : BddAffPerm n) : g.decPerm.toBddAffPerm = g :=
  (PaperLib.Matroid.DecoratedPerm.equivBoundedAffinePerm n).apply_symm_apply g

theorem DecPerm.decPerm_toBddAffPerm (π : DecPerm n) : π.toBddAffPerm.decPerm = π :=
  (PaperLib.Matroid.DecoratedPerm.equivBoundedAffinePerm n).symm_apply_apply π

/-- The bijection between bounded affine permutations and decorated permutations.
Stage C4a of the PaperLib rebase: PaperLib's `(DecoratedPerm.equivBoundedAffinePerm n).symm`, whose two maps
are `BddAffPerm.decPerm` and `DecPerm.toBddAffPerm` (by definition). -/
noncomputable def bddAffPermEquiv : BddAffPerm n ≃ DecPerm n :=
  (PaperLib.Matroid.DecoratedPerm.equivBoundedAffinePerm n).symm

theorem bddAffPerm_equiv :
    ∃ e : BddAffPerm n ≃ DecPerm n,
      (∀ g i, (e g).perm i = g.toFun i) ∧
      (∀ g, (e g).white =
        Finset.univ.filter fun i : Fin n => g.f ((i : ℕ) : ℤ) = ((i : ℕ) : ℤ) + n) ∧
      (∀ π (i : Fin n), (e.symm π).f ((i : ℕ) : ℤ) = π.windowLift i) :=
  ⟨bddAffPermEquiv, fun g i => g.decPerm_perm i, fun g => g.decPerm_white, fun π i => π.affine_window i⟩

end TP
