/- SPDX-License-Identifier: Apache-2.0
   Generated exhaustive case proof; the kernel checks every case. -/
import OG.Defs
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG
theorem catalogue_complete_4 (p : Matching 4) : p.encode ∈ Raw.matchings 4 := by
  have bound : (p.partner (⟨0, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨0, by decide⟩ : Fin 8)).isLt
  have nf : (p.partner (⟨0, by decide⟩ : Fin 8)).val ≠ 0 := by
    intro h; exact p.noFixed (⟨0, by decide⟩ : Fin 8) (Fin.ext h)
  have cases : (p.partner (⟨0, by decide⟩ : Fin 8)).val = 1 ∨ (p.partner (⟨0, by decide⟩ : Fin 8)).val = 2 ∨ (p.partner (⟨0, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨0, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨0, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨0, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨0, by decide⟩ : Fin 8)).val = 7 := by omega
  rcases cases with case1 | case2 | case3 | case4 | case5 | case6 | case7
  · have h0 : p.partner (⟨0, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext case1
    have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := by simpa only [h0] using p.involutive (⟨0, by decide⟩ : Fin 8)
    have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
    have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
      intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
    have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
      intro h
      have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
      have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
      rw [hval, h0] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
      intro h
      have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
      have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
      rw [hval, h1] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 7 := by omega
    rcases cases with case3 | case4 | case5 | case6 | case7
    · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
      have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
        intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case5 | case6 | case7
      · have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 3, 2, 5, 4, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 3, 2, 5, 4, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 3, 2, 6, 7, 4, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 3, 2, 6, 7, 4, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 3, 2, 7, 6, 5, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 3, 2, 7, 6, 5, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
      have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case5 | case6 | case7
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 4, 5, 2, 3, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 4, 5, 2, 3, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 4, 6, 2, 7, 3, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 4, 6, 2, 7, 3, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 4, 7, 2, 6, 5, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 4, 7, 2, 6, 5, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
      have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case4 | case6 | case7
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 5, 4, 3, 2, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 5, 4, 3, 2, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 5, 6, 7, 2, 3, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 5, 6, 7, 2, 3, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 5, 7, 6, 2, 4, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 5, 7, 6, 2, 4, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
      have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h6] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case4 | case5 | case7
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 6, 4, 3, 7, 2, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 6, 4, 3, 7, 2, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 6, 5, 7, 3, 2, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 6, 5, 7, 3, 2, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 6, 7, 5, 4, 2, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 6, 7, 5, 4, 2, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
      have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h7] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 := by omega
      rcases cases with case4 | case5 | case6
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 7, 4, 3, 6, 5, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 7, 4, 3, 6, 5, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 7, 5, 6, 3, 4, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 7, 5, 6, 3, 4, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [1, 0, 7, 6, 5, 4, 3, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [1, 0, 7, 6, 5, 4, 3, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
  · have h0 : p.partner (⟨0, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext case2
    have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := by simpa only [h0] using p.involutive (⟨0, by decide⟩ : Fin 8)
    have bound : (p.partner (⟨1, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨1, by decide⟩ : Fin 8)).isLt
    have nf : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 1 := by
      intro h; exact p.noFixed (⟨1, by decide⟩ : Fin 8) (Fin.ext h)
    have excluded0 : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 0 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 8)
      rw [hval, h0] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have excluded2 : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 2 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 8)
      rw [hval, h2] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have cases : (p.partner (⟨1, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 7 := by omega
    rcases cases with case3 | case4 | case5 | case6 | case7
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
      have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
        intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case5 | case6 | case7
      · have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 3, 0, 1, 5, 4, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 3, 0, 1, 5, 4, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 3, 0, 1, 6, 7, 4, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 3, 0, 1, 6, 7, 4, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 3, 0, 1, 7, 6, 5, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 3, 0, 1, 7, 6, 5, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
      have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case5 | case6 | case7
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 4, 0, 5, 1, 3, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 4, 0, 5, 1, 3, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 4, 0, 6, 1, 7, 3, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 4, 0, 6, 1, 7, 3, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 4, 0, 7, 1, 6, 5, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 4, 0, 7, 1, 6, 5, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
      have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case4 | case6 | case7
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 5, 0, 4, 3, 1, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 5, 0, 4, 3, 1, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 5, 0, 6, 7, 1, 3, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 5, 0, 6, 7, 1, 3, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 5, 0, 7, 6, 1, 4, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 5, 0, 7, 6, 1, 4, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
      have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h6] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case4 | case5 | case7
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 6, 0, 4, 3, 7, 1, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 6, 0, 4, 3, 7, 1, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 6, 0, 5, 7, 3, 1, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 6, 0, 5, 7, 3, 1, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 6, 0, 7, 5, 4, 1, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 6, 0, 7, 5, 4, 1, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
      have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h7] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 := by omega
      rcases cases with case4 | case5 | case6
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 7, 0, 4, 3, 6, 5, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 7, 0, 4, 3, 6, 5, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 7, 0, 5, 6, 3, 4, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 7, 0, 5, 6, 3, 4, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [2, 7, 0, 6, 5, 4, 3, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [2, 7, 0, 6, 5, 4, 3, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
  · have h0 : p.partner (⟨0, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
    have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := by simpa only [h0] using p.involutive (⟨0, by decide⟩ : Fin 8)
    have bound : (p.partner (⟨1, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨1, by decide⟩ : Fin 8)).isLt
    have nf : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 1 := by
      intro h; exact p.noFixed (⟨1, by decide⟩ : Fin 8) (Fin.ext h)
    have excluded0 : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 0 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 8)
      rw [hval, h0] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have excluded3 : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 3 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 8)
      rw [hval, h3] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have cases : (p.partner (⟨1, by decide⟩ : Fin 8)).val = 2 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 7 := by omega
    rcases cases with case2 | case4 | case5 | case6 | case7
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext case2
      have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
        intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case5 | case6 | case7
      · have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 2, 1, 0, 5, 4, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 2, 1, 0, 5, 4, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 2, 1, 0, 6, 7, 4, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 2, 1, 0, 6, 7, 4, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 2, 1, 0, 7, 6, 5, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 2, 1, 0, 7, 6, 5, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
      have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case5 | case6 | case7
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 4, 5, 0, 1, 2, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 4, 5, 0, 1, 2, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 4, 6, 0, 1, 7, 2, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 4, 6, 0, 1, 7, 2, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 4, 7, 0, 1, 6, 5, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 4, 7, 0, 1, 6, 5, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
      have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case4 | case6 | case7
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 5, 4, 0, 2, 1, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 5, 4, 0, 2, 1, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 5, 6, 0, 7, 1, 2, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 5, 6, 0, 7, 1, 2, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 5, 7, 0, 6, 1, 4, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 5, 7, 0, 6, 1, 4, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
      have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded6 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 6 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h6] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case4 | case5 | case7
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 6, 4, 0, 2, 7, 1, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 6, 4, 0, 2, 7, 1, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 6, 5, 0, 7, 2, 1, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 6, 5, 0, 7, 2, 1, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 6, 7, 0, 5, 4, 1, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 6, 7, 0, 5, 4, 1, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
      have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded7 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 7 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h7] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 6 := by omega
      rcases cases with case4 | case5 | case6
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 7, 4, 0, 2, 6, 5, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 7, 4, 0, 2, 6, 5, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 7, 5, 0, 6, 2, 4, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 7, 5, 0, 6, 2, 4, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [3, 7, 6, 0, 5, 4, 2, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [3, 7, 6, 0, 5, 4, 2, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
  · have h0 : p.partner (⟨0, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
    have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := by simpa only [h0] using p.involutive (⟨0, by decide⟩ : Fin 8)
    have bound : (p.partner (⟨1, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨1, by decide⟩ : Fin 8)).isLt
    have nf : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 1 := by
      intro h; exact p.noFixed (⟨1, by decide⟩ : Fin 8) (Fin.ext h)
    have excluded0 : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 0 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 8)
      rw [hval, h0] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have excluded4 : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 4 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 8)
      rw [hval, h4] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have cases : (p.partner (⟨1, by decide⟩ : Fin 8)).val = 2 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 7 := by omega
    rcases cases with case2 | case3 | case5 | case6 | case7
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext case2
      have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case5 | case6 | case7
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 2, 1, 5, 0, 3, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 2, 1, 5, 0, 3, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 2, 1, 6, 0, 7, 3, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 2, 1, 6, 0, 7, 3, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 2, 1, 7, 0, 6, 5, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 2, 1, 7, 0, 6, 5, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
      have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case5 | case6 | case7
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 3, 5, 1, 0, 2, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 3, 5, 1, 0, 2, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 3, 6, 1, 0, 7, 2, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 3, 6, 1, 0, 7, 2, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 3, 7, 1, 0, 6, 5, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 3, 7, 1, 0, 6, 5, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
      have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case3 | case6 | case7
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 5, 3, 2, 0, 1, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 5, 3, 2, 0, 1, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 5, 6, 7, 0, 1, 2, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 5, 6, 7, 0, 1, 2, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 5, 7, 6, 0, 1, 3, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 5, 7, 6, 0, 1, 3, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
      have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded6 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 6 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h6] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case3 | case5 | case7
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 6, 3, 2, 0, 7, 1, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 6, 3, 2, 0, 7, 1, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 6, 5, 7, 0, 2, 1, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 6, 5, 7, 0, 2, 1, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 6, 7, 5, 0, 3, 1, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 6, 7, 5, 0, 3, 1, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
      have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded7 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 7 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h7] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 6 := by omega
      rcases cases with case3 | case5 | case6
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 7, 3, 2, 0, 6, 5, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 7, 3, 2, 0, 6, 5, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 7, 5, 6, 0, 2, 3, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 7, 5, 6, 0, 2, 3, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [4, 7, 6, 5, 0, 3, 2, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [4, 7, 6, 5, 0, 3, 2, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
  · have h0 : p.partner (⟨0, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
    have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := by simpa only [h0] using p.involutive (⟨0, by decide⟩ : Fin 8)
    have bound : (p.partner (⟨1, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨1, by decide⟩ : Fin 8)).isLt
    have nf : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 1 := by
      intro h; exact p.noFixed (⟨1, by decide⟩ : Fin 8) (Fin.ext h)
    have excluded0 : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 0 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 8)
      rw [hval, h0] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have excluded5 : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 5 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 8)
      rw [hval, h5] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have cases : (p.partner (⟨1, by decide⟩ : Fin 8)).val = 2 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 7 := by omega
    rcases cases with case2 | case3 | case4 | case6 | case7
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext case2
      have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case4 | case6 | case7
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 2, 1, 4, 3, 0, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 2, 1, 4, 3, 0, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 2, 1, 6, 7, 0, 3, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 2, 1, 6, 7, 0, 3, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 2, 1, 7, 6, 0, 4, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 2, 1, 7, 6, 0, 4, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
      have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case4 | case6 | case7
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 3, 4, 1, 2, 0, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 3, 4, 1, 2, 0, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 3, 6, 1, 7, 0, 2, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 3, 6, 1, 7, 0, 2, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 3, 7, 1, 6, 0, 4, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 3, 7, 1, 6, 0, 4, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
      have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 6 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case3 | case6 | case7
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨6, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨6, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h; exact p.noFixed (⟨6, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨6, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨6, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨6, by decide⟩ : Fin 8)).val = 7 := by omega
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := by simpa only [h6] using p.involutive (⟨6, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 4, 3, 2, 1, 0, 7, 6] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 4, 3, 2, 1, 0, 7, 6]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 4, 6, 7, 1, 0, 2, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 4, 6, 7, 1, 0, 2, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 4, 7, 6, 1, 0, 3, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 4, 7, 6, 1, 0, 3, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
      have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded6 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 6 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h6] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case3 | case4 | case7
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 6, 3, 2, 7, 0, 1, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 6, 3, 2, 7, 0, 1, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 6, 4, 7, 2, 0, 1, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 6, 4, 7, 2, 0, 1, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext cases
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 6, 7, 4, 3, 0, 1, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 6, 7, 4, 3, 0, 1, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
      have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded7 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 7 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h7] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 6 := by omega
      rcases cases with case3 | case4 | case6
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 7, 3, 2, 6, 0, 4, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 7, 3, 2, 6, 0, 4, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 7, 4, 6, 2, 0, 3, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 7, 4, 6, 2, 0, 3, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext cases
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [5, 7, 6, 4, 3, 0, 2, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [5, 7, 6, 4, 3, 0, 2, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
  · have h0 : p.partner (⟨0, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
    have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := by simpa only [h0] using p.involutive (⟨0, by decide⟩ : Fin 8)
    have bound : (p.partner (⟨1, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨1, by decide⟩ : Fin 8)).isLt
    have nf : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 1 := by
      intro h; exact p.noFixed (⟨1, by decide⟩ : Fin 8) (Fin.ext h)
    have excluded0 : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 0 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 8)
      rw [hval, h0] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have excluded6 : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 6 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 8)
      rw [hval, h6] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have cases : (p.partner (⟨1, by decide⟩ : Fin 8)).val = 2 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 7 := by omega
    rcases cases with case2 | case3 | case4 | case5 | case7
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext case2
      have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h6] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case4 | case5 | case7
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 2, 1, 4, 3, 7, 0, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 2, 1, 4, 3, 7, 0, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 2, 1, 5, 7, 3, 0, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 2, 1, 5, 7, 3, 0, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 2, 1, 7, 5, 4, 0, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 2, 1, 7, 5, 4, 0, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
      have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded6 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 6 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h6] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case4 | case5 | case7
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 3, 4, 1, 2, 7, 0, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 3, 4, 1, 2, 7, 0, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 3, 5, 1, 7, 2, 0, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 3, 5, 1, 7, 2, 0, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 3, 7, 1, 5, 4, 0, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 3, 7, 1, 5, 4, 0, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
      have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded6 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 6 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h6] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case3 | case5 | case7
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 7 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 4, 3, 2, 1, 7, 0, 5] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 4, 3, 2, 1, 7, 0, 5]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 4, 5, 7, 1, 2, 0, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 4, 5, 7, 1, 2, 0, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 4, 7, 5, 1, 3, 0, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 4, 7, 5, 1, 3, 0, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
      have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded6 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 6 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h6] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 7 := by omega
      rcases cases with case3 | case4 | case7
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 7 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 5, 3, 2, 7, 1, 0, 4] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 5, 3, 2, 7, 1, 0, 4]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 7 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext cases
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 5, 4, 7, 2, 1, 0, 3] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 5, 4, 7, 2, 1, 0, 3]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
        have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext cases
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 5, 7, 4, 3, 1, 0, 2] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 5, 7, 4, 3, 1, 0, 2]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
      have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded6 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 6 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h6] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded7 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 7 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h7] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 5 := by omega
      rcases cases with case3 | case4 | case5
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 7, 3, 2, 5, 4, 0, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 7, 3, 2, 5, 4, 0, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 7, 4, 5, 2, 3, 0, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 7, 4, 5, 2, 3, 0, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext cases
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [6, 7, 5, 4, 3, 2, 0, 1] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [6, 7, 5, 4, 3, 2, 0, 1]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
  · have h0 : p.partner (⟨0, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext case7
    have h7 : p.partner (⟨7, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := by simpa only [h0] using p.involutive (⟨0, by decide⟩ : Fin 8)
    have bound : (p.partner (⟨1, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨1, by decide⟩ : Fin 8)).isLt
    have nf : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 1 := by
      intro h; exact p.noFixed (⟨1, by decide⟩ : Fin 8) (Fin.ext h)
    have excluded0 : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 0 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 8)
      rw [hval, h0] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have excluded7 : (p.partner (⟨1, by decide⟩ : Fin 8)).val ≠ 7 := by
      intro h
      have hval : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
      have hinv := p.involutive (⟨1, by decide⟩ : Fin 8)
      rw [hval, h7] at hinv
      have := congrArg Fin.val hinv
      contradiction
    have cases : (p.partner (⟨1, by decide⟩ : Fin 8)).val = 2 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨1, by decide⟩ : Fin 8)).val = 6 := by omega
    rcases cases with case2 | case3 | case4 | case5 | case6
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext case2
      have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h7] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h
        have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
        rw [hval, h2] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 := by omega
      rcases cases with case4 | case5 | case6
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 2, 1, 4, 3, 6, 5, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 2, 1, 4, 3, 6, 5, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 2, 1, 5, 6, 3, 4, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 2, 1, 5, 6, 3, 4, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 2, 1, 6, 5, 4, 3, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 2, 1, 6, 5, 4, 3, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
      have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded7 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 7 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h7] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded3 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 3 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h3] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 6 := by omega
      rcases cases with case4 | case5 | case6
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 3, 4, 1, 2, 6, 5, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 3, 4, 1, 2, 6, 5, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 3, 5, 1, 6, 2, 4, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 3, 5, 1, 6, 2, 4, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 3, 6, 1, 5, 4, 2, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 3, 6, 1, 5, 4, 2, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
      have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded7 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 7 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h7] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded4 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 4 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h4] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 5 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 6 := by omega
      rcases cases with case3 | case5 | case6
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨5, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨5, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h; exact p.noFixed (⟨5, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨5, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨5, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨5, by decide⟩ : Fin 8)).val = 6 := by omega
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := by simpa only [h5] using p.involutive (⟨5, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 4, 3, 2, 1, 6, 5, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 4, 3, 2, 1, 6, 5, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 4, 5, 6, 1, 2, 3, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 4, 5, 6, 1, 2, 3, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 4, 6, 5, 1, 3, 2, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 4, 6, 5, 1, 3, 2, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
      have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded7 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 7 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h7] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded5 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 5 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h5] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 6 := by omega
      rcases cases with case3 | case4 | case6
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 6 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 5, 3, 2, 6, 1, 4, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 5, 3, 2, 6, 1, 4, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 6 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext cases
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 5, 4, 6, 2, 1, 3, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 5, 4, 6, 2, 1, 3, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
        have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext cases
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 5, 6, 4, 3, 1, 2, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 5, 6, 4, 3, 1, 2, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
    · have h1 : p.partner (⟨1, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext case6
      have h6 : p.partner (⟨6, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := by simpa only [h1] using p.involutive (⟨1, by decide⟩ : Fin 8)
      have bound : (p.partner (⟨2, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨2, by decide⟩ : Fin 8)).isLt
      have nf : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 2 := by
        intro h; exact p.noFixed (⟨2, by decide⟩ : Fin 8) (Fin.ext h)
      have excluded0 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 0 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h0] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded7 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 7 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h7] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded1 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 1 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h1] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have excluded6 : (p.partner (⟨2, by decide⟩ : Fin 8)).val ≠ 6 := by
        intro h
        have hval : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
        have hinv := p.involutive (⟨2, by decide⟩ : Fin 8)
        rw [hval, h6] at hinv
        have := congrArg Fin.val hinv
        contradiction
      have cases : (p.partner (⟨2, by decide⟩ : Fin 8)).val = 3 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 4 ∨ (p.partner (⟨2, by decide⟩ : Fin 8)).val = 5 := by omega
      rcases cases with case3 | case4 | case5
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext case3
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨4, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨4, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h; exact p.noFixed (⟨4, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded3 : (p.partner (⟨4, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h
          have hval : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨4, by decide⟩ : Fin 8)
          rw [hval, h3] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨4, by decide⟩ : Fin 8)).val = 5 := by omega
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := by simpa only [h4] using p.involutive (⟨4, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 6, 3, 2, 5, 4, 1, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 6, 3, 2, 5, 4, 1, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext case4
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded4 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 4 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h4] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 5 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext cases
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 6, 4, 5, 2, 3, 1, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 6, 4, 5, 2, 3, 1, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
      · have h2 : p.partner (⟨2, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext case5
        have h5 : p.partner (⟨5, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := by simpa only [h2] using p.involutive (⟨2, by decide⟩ : Fin 8)
        have bound : (p.partner (⟨3, by decide⟩ : Fin 8)).val < 8 := (p.partner (⟨3, by decide⟩ : Fin 8)).isLt
        have nf : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 3 := by
          intro h; exact p.noFixed (⟨3, by decide⟩ : Fin 8) (Fin.ext h)
        have excluded0 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 0 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h0] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded7 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 7 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h7] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded1 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 1 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h1] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded6 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 6 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h6] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded2 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 2 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h2] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have excluded5 : (p.partner (⟨3, by decide⟩ : Fin 8)).val ≠ 5 := by
          intro h
          have hval : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h
          have hinv := p.involutive (⟨3, by decide⟩ : Fin 8)
          rw [hval, h5] at hinv
          have := congrArg Fin.val hinv
          contradiction
        have cases : (p.partner (⟨3, by decide⟩ : Fin 8)).val = 4 := by omega
        have h3 : p.partner (⟨3, by decide⟩ : Fin 8) = (⟨4, by decide⟩ : Fin 8) := Fin.ext cases
        have h4 : p.partner (⟨4, by decide⟩ : Fin 8) = (⟨3, by decide⟩ : Fin 8) := by simpa only [h3] using p.involutive (⟨3, by decide⟩ : Fin 8)
        have hp : p.encode = [7, 6, 5, 4, 3, 2, 1, 0] := by
          change [(p.partner (⟨0, by decide⟩ : Fin 8)).val, (p.partner (⟨1, by decide⟩ : Fin 8)).val, (p.partner (⟨2, by decide⟩ : Fin 8)).val, (p.partner (⟨3, by decide⟩ : Fin 8)).val, (p.partner (⟨4, by decide⟩ : Fin 8)).val, (p.partner (⟨5, by decide⟩ : Fin 8)).val, (p.partner (⟨6, by decide⟩ : Fin 8)).val, (p.partner (⟨7, by decide⟩ : Fin 8)).val] = [7, 6, 5, 4, 3, 2, 1, 0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hp]
        decide +kernel
end OG
#print axioms OG.catalogue_complete_4
