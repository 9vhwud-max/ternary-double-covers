import Ternary.CanaryUnequalA

/-! Level case: Four, part 1 of 2. -/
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

theorem both0 : levelTest 5 key5 key5 (slab 5 0)=true := by decide +kernel

theorem both1 : levelTest 5 key5 key5 (slab 5 1)=true := by decide +kernel

theorem both2 : levelTest 5 key5 key5 (slab 5 2)=true := by decide +kernel

end Ternary.Canary
