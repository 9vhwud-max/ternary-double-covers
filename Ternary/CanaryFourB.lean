import Ternary.CanaryFourA

/-! Level case: Four, part 2 of 2. -/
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

theorem both3 : levelTest 5 key5 key5 (slab 5 3)=true := by decide +kernel

theorem both4 : levelTest 5 key5 key5 (slab 5 4)=true := by decide +kernel

theorem bothAll : Clear 5 key5 key5 := by
  intro z
  have := Nat.mod_lt (serial z) (show 0<5 by decide)
  rcases (show serial z%5=0 ∨ serial z%5=1 ∨ serial z%5=2 ∨ serial z%5=3 ∨ serial z%5=4 by omega) with
    h|h|h|h|h
  · exact by_code z h both0
  · exact by_code z h both1
  · exact by_code z h both2
  · exact by_code z h both3
  · exact by_code z h both4

end Ternary.Canary
