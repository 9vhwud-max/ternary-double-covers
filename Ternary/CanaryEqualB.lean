import Ternary.CanaryEqualA

/-! Level case: Equal, part 2 of 3. -/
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

theorem equal4 : levelTest 3 key4 key4 (slab 11 4)=true := by decide +kernel

theorem equal5 : levelTest 3 key4 key4 (slab 11 5)=true := by decide +kernel

theorem equal6 : levelTest 3 key4 key4 (slab 11 6)=true := by decide +kernel

theorem equal7 : levelTest 3 key4 key4 (slab 11 7)=true := by decide +kernel

end Ternary.Canary
