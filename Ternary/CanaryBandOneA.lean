import Ternary.CanaryBandTwoC

/-! Checked pairs for leading key 1, band 1 of 5. -/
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

theorem lane1_0 : group keep key1 0 1=true := by decide +kernel

theorem lane1_1 : group keep key1 1 2=true := by decide +kernel

theorem lane1_3 : group keep key1 3 3=true := by decide +kernel

theorem lane1_6 : group keep key1 6 4=true := by decide +kernel

theorem lane1_10 : group keep key1 10 3=true := by decide +kernel

end Ternary.Canary
