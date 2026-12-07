import Riscfree.RV32.Memmove.Tables

namespace Riscfree.RV32.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part4Decodes : TableDecodes part4 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part4 [privilege, landingPad, misaRead, multiply]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part5Decodes : TableDecodes part5 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part5 [privilege, landingPad, misaRead, multiply]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part6Decodes : TableDecodes part6 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part6 [privilege, landingPad, misaRead, multiply]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part7Decodes : TableDecodes part7 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part7 [privilege, landingPad, misaRead, multiply]

end Riscfree.RV32.Memmove
