import Riscfree.RV32.Memmove.Tables

namespace Riscfree.RV32.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part0Decodes : TableDecodes part0 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part0 [privilege, landingPad, misaRead, multiply]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part1Decodes : TableDecodes part1 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part1 [privilege, landingPad, misaRead, multiply]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part2Decodes : TableDecodes part2 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part2 [privilege, landingPad, misaRead, multiply]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part3Decodes : TableDecodes part3 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part3 [privilege, landingPad, misaRead, multiply]

end Riscfree.RV32.Memmove
