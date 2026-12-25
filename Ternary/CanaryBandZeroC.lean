import Ternary.CanaryBandZeroB

/-! Checked pairs for leading key 0, band 3 of 11. -/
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

theorem lane0_13_38 : frag key0 key0 38 12=true := by decide +kernel

theorem lane0_13_50 : frag key0 key0 50 3=true := by decide +kernel

theorem lane0_13_53 : frag key0 key0 53 5=true := by decide +kernel

theorem lane0_13_58 : frag key0 key0 58 4=true := by decide +kernel

theorem lane0_13_62 : frag key0 key0 62 3=true := by decide +kernel

theorem lane0_13_65 : frag key0 key0 65 3=true := by decide +kernel

end Ternary.Canary
