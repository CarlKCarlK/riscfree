import Riscfree.RV32.Memmove.Decode0
import Riscfree.RV32.Memmove.Decode1
import Riscfree.RV32.Memmove.Decode2
import Riscfree.RV32.Memmove.Decode3

namespace Riscfree.RV32.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM

private theorem appendDecodes {left right : Code}
    (first : TableDecodes left) (second : TableDecodes right) :
    TableDecodes (left ++ right) := by
  intro state privilege landingPad misa misaRead multiply instruction member
  rcases List.mem_append.mp member with h | h
  · exact first state privilege landingPad misaRead multiply _ h
  · exact second state privilege landingPad misaRead multiply _ h

theorem bodyDecodes : TableDecodes body := by
  unfold body
  repeat' apply appendDecodes
  all_goals first
    | exact part0Decodes | exact part1Decodes | exact part2Decodes | exact part3Decodes
    | exact part4Decodes | exact part5Decodes | exact part6Decodes | exact part7Decodes
    | exact part8Decodes | exact part9Decodes | exact part10Decodes | exact part11Decodes
    | exact part12Decodes | exact part13Decodes | exact part14Decodes | exact part15Decodes

end Riscfree.RV32.Memmove
