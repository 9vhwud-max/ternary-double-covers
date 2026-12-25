import Ternary.CanaryBandZeroA

/-! Checked pairs for leading key 0, band 2 of 11. -/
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

theorem lane0_5 : group keep key0 5 3=true := by decide +kernel

theorem lane0_8 : group keep key0 8 4=true := by decide +kernel

theorem lane0_12 : group keep key0 12 1=true := by decide +kernel

theorem lane0_13_13 : frag key0 key0 13 17=true := by decide +kernel

theorem lane0_13_30 : frag key0 key0 30 8=true := by decide +kernel

end Ternary.Canary
