import Ternary.CanaryBandOneC

/-! Checked pairs for leading key 1, band 4 of 5. -/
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

theorem lane1_28 : group keep key1 28 2=true := by decide +kernel

theorem lane1_30 : group keep key1 30 4=true := by decide +kernel

theorem lane1_34 : group keep key1 34 2=true := by decide +kernel

theorem lane1_36 : group keep key1 36 1=true := by decide +kernel

theorem lane1_37 : group keep key1 37 3=true := by decide +kernel

end Ternary.Canary
