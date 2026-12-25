import Ternary.CanaryEqualB

/-! Level case: Equal, part 3 of 3. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest)
open Spruce (Rib)
variable {p q x y z : Seat}
set_option maxHeartbeats 95000000

theorem equal8 : levelTest 3 key4 key4 (slab 11 8)=true := by decide +kernel

theorem equal9 : levelTest 3 key4 key4 (slab 11 9)=true := by decide +kernel

theorem equal10 : levelTest 3 key4 key4 (slab 11 10)=true := by decide +kernel

theorem equalAll : Clear 3 key4 key4 := by
  intro z
  have := Nat.mod_lt (serial z) (show 0<11 by decide)
  rcases (show serial z%11=0 ∨ serial z%11=1 ∨ serial z%11=2 ∨ serial z%11=3 ∨ serial z%11=4 ∨ serial z%11=5 ∨ serial z%11=6 ∨ serial z%11=7 ∨ serial z%11=8 ∨ serial z%11=9 ∨ serial z%11=10 by omega) with
    h|h|h|h|h|h|h|h|h|h|h
  · exact by_code z h equal0
  · exact by_code z h equal1
  · exact by_code z h equal2
  · exact by_code z h equal3
  · exact by_code z h equal4
  · exact by_code z h equal5
  · exact by_code z h equal6
  · exact by_code z h equal7
  · exact by_code z h equal8
  · exact by_code z h equal9
  · exact by_code z h equal10

end Ternary.Canary
