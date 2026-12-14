/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4Defs
import OG.Trichotomy

set_option backward.isDefEq.respectTransparency false
namespace OG.L4

lemma exchange_xing_candidate {N : ℕ} (t : Matching N) (g : Fin (2*N)) (h : t.partner g ≠ succ g) :
    (¬ crosses g (t.partner g) (succ g) (t.partner (succ g)) → xing (exchange t g) = xing t + 1) ∧
    (crosses g (t.partner g) (succ g) (t.partner (succ g)) → xing (exchange t g) + 1 = xing t) := by
  have hget : t.encode.getD ((g.val+1) % (2*N)) 0 = (t.partner (succ g)).val :=
    L1.encode_get t (succ g)
  have hc : Raw.stateC t.encode g.val = false := by
    simp only [Raw.stateC, L1.encode_length, L1.encode_get, beq_eq_false_iff_ne]
    exact fun he => h (Fin.ext he)
  constructor
  · intro hx
    apply ((OG.trichotomy t g).1 ?_).2.2.1
    simp only [liftable, Raw.liftable, Raw.stateB, hc, Bool.not_false, Bool.true_and,
      L1.encode_length, L1.encode_get, hget, Bool.not_eq_true']
    simpa only [crosses, Bool.not_eq_true, succ] using hx
  · intro hx
    apply ((OG.trichotomy t g).2.1 ?_).2.2.1
    simp only [stateB, Raw.stateB, hc, Bool.not_false, Bool.true_and,
      L1.encode_length, L1.encode_get, hget]
    exact hx

end OG.L4
