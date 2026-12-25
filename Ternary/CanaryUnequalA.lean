import Ternary.CanaryEqualC

/-! Level case: Unequal, part 1 of 1. -/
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

theorem unequal0 : levelTest 3 key4 mate (slab 3 0)=true := by decide +kernel

theorem unequal1 : levelTest 3 key4 mate (slab 3 1)=true := by decide +kernel

theorem unequal2 : levelTest 3 key4 mate (slab 3 2)=true := by decide +kernel

theorem unequalAll : Clear 3 key4 mate := by
  intro z
  have := Nat.mod_lt (serial z) (show 0<3 by decide)
  rcases (show serial z%3=0 ∨ serial z%3=1 ∨ serial z%3=2 by omega) with
    h|h|h
  · exact by_code z h unequal0
  · exact by_code z h unequal1
  · exact by_code z h unequal2

end Ternary.Canary
