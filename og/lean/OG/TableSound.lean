/- SPDX-License-Identifier: Apache-2.0 -/
import OG.TableCertificate
set_option backward.isDefEq.respectTransparency false
namespace OG.TableCertificate

theorem table_exact {N : ℕ} (hlo : 1 ≤ N) (hhi : N ≤ 4)
    (hd : DecodeLaw N) (hc : ClosedLaw N) (hs : StepLaw N) (s t : Index N) :
    bit N s.val t.val = true ↔ OG.UncrossLE (decode N s.val) (decode N t.val) := by
  let edge := fun a b : Index N => a.val ∈ next N b.val
  have decrease : ∀ a b, edge a b → OG.xing (decode N a.val) < OG.xing (decode N b.val) := by
    intro a b hab
    have hh := ((covers_iff hd hc a b).mpr hab).2
    omega
  have equation : ∀ a b : Index N, bit N a.val b.val = true ↔
      a = b ∨ ∃ u, edge u b ∧ bit N a.val u.val = true := by
    intro a b
    rw [hs a b]
    constructor
    · rintro (heq | h)
      · exact .inl heq
      · obtain ⟨u,hu,hub⟩ := List.any_eq_true.mp h
        exact .inr ⟨⟨u,next_bound hc b hu⟩,hu,hub⟩
    · rintro (heq | ⟨u,hu,hub⟩)
      · exact .inl heq
      · exact .inr (List.any_eq_true.mpr ⟨u.val,hu,hub⟩)
  have exactIdx := OG.reachability_of_certificate (fun i : Index N => OG.xing (decode N i.val))
    edge (fun a b => bit N a.val b.val = true) decrease equation
  constructor
  · intro h
    have path := (exactIdx s t).mp h
    have moved : Relation.ReflTransGen OG.Covers (decode N s.val) (decode N t.val) :=
      Relation.ReflTransGen.lift (fun i : Index N => decode N i.val)
        (fun a b hab => (covers_iff hd hc a b).mpr hab) _ _ path
    exact (OG.closures_agree_small N hlo hhi _ _).mp moved
  · intro h
    have path := (OG.closures_agree_small N hlo hhi _ _).mpr h
    have moved : Relation.ReflTransGen edge
        (smallIndex N hlo hhi (decode N s.val)) (smallIndex N hlo hhi (decode N t.val)) :=
      Relation.ReflTransGen.lift (smallIndex N hlo hhi)
        (fun a b hab => (covers_iff hd hc _ _).mp (by
          simpa only [smallIndex,decode_index hlo hhi hd] using hab)) _ _ path
    have inv (i : Index N) : smallIndex N hlo hhi (decode N i.val) = i := by
      apply Fin.ext
      exact (hd i).2
    rw [inv,inv] at moved
    exact (exactIdx s t).mpr moved
end OG.TableCertificate
