import Ternary.CanaryGlue

/-! Checked pairs for leading key 3, band 1 of 2. -/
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

theorem lane3_0 : group keep key3 0 2=true := by decide +kernel

theorem lane3_2 : group keep key3 2 1=true := by decide +kernel

theorem lane3_3 : group keep key3 3 1=true := by decide +kernel

theorem lane3_4 : group keep key3 4 5=true := by decide +kernel

theorem lane3_9 : group keep key3 9 4=true := by decide +kernel

theorem lane3_13_13 : frag key3 key3 13 4=true := by decide +kernel

end Ternary.Canary
