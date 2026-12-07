import InstructionTests.Supported

/-!
# Exhaustive decoding regression for full acceptance

Sail's original checked decoder (`decode_table`, the fallback of the fast
decoding tactics) decodes every entry of `InstructionTests.Supported.encodings`,
all 45 supported mnemonics with extreme fields. This takes about three
minutes to build, so it runs only in full acceptance
(`just full-acceptance-decode`), not in the ordinary build. The ordinary
build checks the same table through the reusable agreement theorems
(`encodingsDecodeByClass`).
-/

namespace FullAcceptance.SupportedDecode

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 InstructionTests.Supported

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem encodingsDecode (state : Machine) {misa : RegisterType Register.misa}
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (multiply : _get_Misa_M misa = 1#1) :
    ∀ entry ∈ encodings, ext_decode entry.1 state = .ok entry.2 state := by
  decode_table encodings [privilege, landingPad, misaRead, multiply]

end FullAcceptance.SupportedDecode
