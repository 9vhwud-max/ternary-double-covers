import Ternary.CanaryIndexes

/-! Level case: Equal, part 1 of 3. -/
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

theorem equal0 : levelTest 3 key4 key4 (slab 11 0)=true := by decide +kernel

theorem equal1 : levelTest 3 key4 key4 (slab 11 1)=true := by decide +kernel

theorem equal2 : levelTest 3 key4 key4 (slab 11 2)=true := by decide +kernel

theorem equal3 : levelTest 3 key4 key4 (slab 11 3)=true := by decide +kernel

end Ternary.Canary
