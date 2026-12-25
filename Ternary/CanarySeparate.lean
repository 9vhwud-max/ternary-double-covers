import Ternary.CanaryFourB

/-! The four remaining pairs of leading labels. -/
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

theorem small0 : levelTest 5 key4 key5 always=true := by decide +kernel

theorem small1 : levelTest 5 key4 bend always=true := by decide +kernel

theorem small2 : levelTest 5 key4 fork always=true := by decide +kernel

theorem small3 : levelTest 5 key5 bend always=true := by decide +kernel

end Ternary.Canary
