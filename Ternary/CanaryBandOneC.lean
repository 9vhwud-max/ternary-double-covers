import Ternary.CanaryBandOneB

/-! Checked pairs for leading key 1, band 3 of 5. -/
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

theorem lane1_15 : group keep key1 15 1=true := by decide +kernel

theorem lane1_16 : group keep key1 16 1=true := by decide +kernel

theorem lane1_17 : group keep key1 17 1=true := by decide +kernel

theorem lane1_18 : group keep key1 18 4=true := by decide +kernel

theorem lane1_22 : group keep key1 22 6=true := by decide +kernel

end Ternary.Canary
