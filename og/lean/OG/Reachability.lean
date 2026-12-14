/- SPDX-License-Identifier: Apache-2.0
   Generic proof bridge for finite reachability certificates. -/
import OG.Defs
set_option backward.isDefEq.respectTransparency false
namespace OG

theorem encode_injective (N : ℕ) : Function.Injective (@Matching.encode N) := by
  intro p q h
  have hf : p.partner = q.partner := by
    funext i
    apply Fin.ext
    exact (List.map_inj_left.mp h) i (by simp)
  cases p
  cases q
  cases hf
  rfl

/-- A decreasing predecessor equation uniquely specifies reflexive reachability. -/
theorem reachability_of_certificate {α : Type*} (rank : α → ℕ)
    (edge table : α → α → Prop)
    (decrease : ∀ s t, edge s t → rank s < rank t)
    (equation : ∀ s t, table s t ↔ s = t ∨ ∃ u, edge u t ∧ table s u) :
    ∀ s t, table s t ↔ Relation.ReflTransGen edge s t := by
  have sound : ∀ k, ∀ t, rank t = k → ∀ s, table s t → Relation.ReflTransGen edge s t := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro t ht s hs
      rcases (equation s t).mp hs with heq | ⟨u,hu,hsu⟩
      · subst s
        exact .refl
      · exact (ih (rank u) (by simpa [ht] using decrease u t hu) u rfl s hsu).tail hu
  intro s t
  constructor
  · exact sound (rank t) t rfl s
  · intro h
    induction h with
    | refl => exact (equation _ _).mpr (.inl rfl)
    | tail h edge ih => exact (equation _ _).mpr (.inr ⟨_,edge,ih⟩)

/-- A successful finite expansion has only reached vertices connected to its seed. -/
theorem connected_sound (vertices : List ℕ) (adj : ℕ → ℕ → Bool)
    (symm : ∀ a b, adj a b = true → adj b a = true)
    (h : Raw.connected vertices adj = true) :
    ∀ a ∈ vertices, ∀ b ∈ vertices,
      Relation.ReflTransGen (fun x y => x ∈ vertices ∧ y ∈ vertices ∧ adj x y = true) a b := by
  cases vertices with
  | nil => simp
  | cons seed rest =>
    let edge := fun x y => x ∈ seed::rest ∧ y ∈ seed::rest ∧ adj x y = true
    let good := fun seen : List ℕ => ∀ x ∈ seen, Relation.ReflTransGen edge seed x
    have initial : good [seed] := by
      intro x hx
      have : x = seed := by simpa using hx
      subst x
      exact .refl
    have extend (seen : List ℕ) (hs : good seen) :
        good ((seen ++ (seed::rest).filter (fun b => seen.any (fun c => adj b c))).dedup) := by
      intro x hx
      simp only [List.mem_dedup,List.mem_append,List.mem_filter,List.any_eq_true] at hx
      rcases hx with hx | ⟨hx,c,hc,hxc⟩
      · exact hs x hx
      · have path := hs c hc
        have hcV : c ∈ seed::rest := by
          cases path with
          | refl => simp
          | tail _ h => exact h.2.1
        exact path.tail ⟨hcV,hx,symm x c hxc⟩
    have foldgood (steps : List ℕ) (seen : List ℕ) (hs : good seen) :
        good (steps.foldl (fun seen _ =>
          (seen ++ (seed::rest).filter (fun b => seen.any (fun c => adj b c))).dedup) seen) := by
      induction steps generalizing seen with
      | nil => exact hs
      | cons k steps ih => exact ih _ (extend _ hs)
    let reached := (List.range (seed::rest).length).foldl (fun seen _ =>
      (seen ++ (seed::rest).filter (fun b => seen.any (fun c => adj b c))).dedup) [seed]
    have paths := foldgood (List.range (seed::rest).length) [seed] initial
    change good reached at paths
    change (seed::rest).all reached.contains = true at h
    intro a ha b hb
    have pa := paths a (by simpa using (List.all_eq_true.mp h) a ha)
    have pb := paths b (by simpa using (List.all_eq_true.mp h) b hb)
    have rev : ∀ {x y}, edge x y → edge y x := by
      rintro x y ⟨hx,hy,hxy⟩
      exact ⟨hy,hx,symm x y hxy⟩
    have reverse : ∀ {x y}, Relation.ReflTransGen edge x y → Relation.ReflTransGen edge y x := by
      intro x y path
      induction path with
      | refl => exact .refl
      | tail _ e ih => exact (Relation.ReflTransGen.single (rev e)).trans ih
    exact (reverse pa).trans pb

end OG
