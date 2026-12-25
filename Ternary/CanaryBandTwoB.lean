import Ternary.CanaryBandTwoA

/-! Checked pairs for leading key 2, band 2 of 3. -/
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

theorem lane2_13_23 : frag key2 key2 23 7=true := by decide +kernel

theorem lane2_13_30 : frag key2 key2 30 3=true := by decide +kernel

theorem lane2_13_33 : frag key2 key2 33 4=true := by decide +kernel

theorem lane2_13 : group keep key2 13 1=true := by
  have u23 := merge key2 key2 13 4 17 6 10 lane2_13_13 lane2_13_17 rfl rfl
  have u30 := merge key2 key2 13 10 23 7 17 u23 lane2_13_23 rfl rfl
  have u33 := merge key2 key2 13 17 30 3 20 u30 lane2_13_30 rfl rfl
  have u37 := merge key2 key2 13 20 33 4 24 u33 lane2_13_33 rfl rfl
  exact slot u37 (by decide +kernel) (by decide +kernel)

theorem lane2_14 : group keep key2 14 2=true := by decide +kernel

theorem lane2_16 : group keep key2 16 2=true := by decide +kernel

theorem lane2_18 : group keep key2 18 2=true := by decide +kernel

end Ternary.Canary
