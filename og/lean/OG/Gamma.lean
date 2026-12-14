/- SPDX-License-Identifier: Apache-2.0 -/
import OG.GammaBridge
import OG.Finite_gamma_small
import Mathlib.Tactic.IntervalCases
import OG.CertDecodeLaw1
import OG.CertClosedLaw1
import OG.CertStepLaw1
import OG.CertDecodeLaw2
import OG.CertClosedLaw2
import OG.CertStepLaw2
import OG.CertDecodeLaw3
import OG.CertClosedLaw3
import OG.CertStepLaw3
import OG.CertDecodeLaw4
import OG.CertClosedLaw4
import OG.CertStepLaw4
namespace OG

theorem gamma_connected_small (N : ℕ) (hlo : 1 ≤ N) (hhi : N ≤ 4)
    (sigma tau : Matching N) (h : UncrossLE sigma tau) : GammaConnected sigma tau := by
  interval_cases N
  · exact TableCertificate.gamma_of_certificate (by decide) (by decide)
      TableCertificate.decodelaw_1 TableCertificate.closedlaw_1 TableCertificate.steplaw_1
      (gamma_small.1) sigma tau h
  · exact TableCertificate.gamma_of_certificate (by decide) (by decide)
      TableCertificate.decodelaw_2 TableCertificate.closedlaw_2 TableCertificate.steplaw_2
      (gamma_small.2.1) sigma tau h
  · exact TableCertificate.gamma_of_certificate (by decide) (by decide)
      TableCertificate.decodelaw_3 TableCertificate.closedlaw_3 TableCertificate.steplaw_3
      (gamma_small.2.2.1) sigma tau h
  · exact TableCertificate.gamma_of_certificate (by decide) (by decide)
      TableCertificate.decodelaw_4 TableCertificate.closedlaw_4 TableCertificate.steplaw_4
      (gamma_small.2.2.2) sigma tau h
end OG
#print axioms OG.gamma_connected_small
