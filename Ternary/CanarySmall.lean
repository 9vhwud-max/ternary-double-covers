import Ternary.CanaryLeaves

/-! The smallest pools. -/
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

theorem hit6a : group keep key6 0 73=true := by decide +kernel

theorem hit5a : group keep key5 0 1=true := by decide +kernel

theorem hit4b : group keep key4 1 1=true := by decide +kernel

end Ternary.Canary
