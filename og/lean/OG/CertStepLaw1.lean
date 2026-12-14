/- SPDX-License-Identifier: Apache-2.0 -/
import OG.TableCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG.TableCertificate
theorem steplaw_1 : StepLaw 1 := by decide +kernel
end OG.TableCertificate
