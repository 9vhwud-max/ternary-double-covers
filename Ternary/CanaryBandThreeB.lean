import Ternary.CanaryBandThreeA

/-! Checked pairs for leading key 3, band 2 of 2. -/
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

theorem lane3_13_17 : frag key3 key3 17 5=true := by decide +kernel

theorem lane3_13_22 : frag key3 key3 22 3=true := by decide +kernel

theorem lane3_13 : group keep key3 13 1=true := by
  have u22 := merge key3 key3 13 4 17 5 9 lane3_13_13 lane3_13_17 rfl rfl
  have u25 := merge key3 key3 13 9 22 3 12 u22 lane3_13_22 rfl rfl
  exact slot u25 (by decide +kernel) (by decide +kernel)

theorem lane3_14 : group keep key3 14 2=true := by decide +kernel

theorem lane3_16 : group keep key3 16 5=true := by decide +kernel

theorem lane3_21 : group keep key3 21 52=true := by decide +kernel

theorem leader3 : group keep key3 0 73=true := by
  have c3 : group keep key3 0 3=true := combine key3 2 1 3 lane3_0 lane3_2 rfl
  have c4 : group keep key3 0 4=true := combine key3 3 1 4 c3 lane3_3 rfl
  have c9 : group keep key3 0 9=true := combine key3 4 5 9 c4 lane3_4 rfl
  have c13 : group keep key3 0 13=true := combine key3 9 4 13 c9 lane3_9 rfl
  have c14 : group keep key3 0 14=true := combine key3 13 1 14 c13 lane3_13 rfl
  have c16 : group keep key3 0 16=true := combine key3 14 2 16 c14 lane3_14 rfl
  have c21 : group keep key3 0 21=true := combine key3 16 5 21 c16 lane3_16 rfl
  exact combine key3 21 52 73 c21 lane3_21 rfl

end Ternary.Canary
