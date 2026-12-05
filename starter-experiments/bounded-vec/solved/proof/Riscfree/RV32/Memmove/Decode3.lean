import Riscfree.RV32.Memmove.Tables

namespace Riscfree.RV32.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part12Decodes : TableDecodes part12 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part12 [privilege, landingPad, misaRead, multiply]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part13Decodes : TableDecodes part13 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part13 [privilege, landingPad, misaRead, multiply]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part14Decodes : TableDecodes part14 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part14 [privilege, landingPad, misaRead, multiply]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part15Decodes : TableDecodes part15 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part15 [privilege, landingPad, misaRead, multiply]

end Riscfree.RV32.Memmove
