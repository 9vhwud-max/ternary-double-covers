import Ternary.CanaryBandThreeB

/-! Checked pairs for leading key 2, band 1 of 3. -/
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

theorem lane2_0 : group keep key2 0 2=true := by decide +kernel

theorem lane2_2 : group keep key2 2 3=true := by decide +kernel

theorem lane2_5 : group keep key2 5 8=true := by decide +kernel

theorem lane2_13_13 : frag key2 key2 13 4=true := by decide +kernel

theorem lane2_13_17 : frag key2 key2 17 6=true := by decide +kernel

end Ternary.Canary
