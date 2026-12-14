/- SPDX-License-Identifier: Apache-2.0 -/
import OG.TableCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG.TableCertificate
theorem decodelaw_3 : DecodeLaw 3 := by decide +kernel
end OG.TableCertificate
