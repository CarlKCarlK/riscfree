import Riscfree.RV32.Memmove.Tables

namespace Riscfree.RV32.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part8Decodes : TableDecodes part8 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part8 [privilege, landingPad, misaRead, multiply]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part9Decodes : TableDecodes part9 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part9 [privilege, landingPad, misaRead, multiply]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part10Decodes : TableDecodes part10 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part10 [privilege, landingPad, misaRead, multiply]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem part11Decodes : TableDecodes part11 := by
  intro state privilege landingPad misa misaRead multiply
  decode_table part11 [privilege, landingPad, misaRead, multiply]

end Riscfree.RV32.Memmove
