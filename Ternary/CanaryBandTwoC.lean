import Ternary.CanaryBandTwoB

/-! Checked pairs for leading key 2, band 3 of 3. -/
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

theorem lane2_20 : group keep key2 20 4=true := by decide +kernel

theorem lane2_24 : group keep key2 24 2=true := by decide +kernel

theorem lane2_26 : group keep key2 26 4=true := by decide +kernel

theorem lane2_30 : group keep key2 30 4=true := by decide +kernel

theorem lane2_34 : group keep key2 34 39=true := by decide +kernel

theorem leader2 : group keep key2 0 73=true := by
  have c5 : group keep key2 0 5=true := combine key2 2 3 5 lane2_0 lane2_2 rfl
  have c13 : group keep key2 0 13=true := combine key2 5 8 13 c5 lane2_5 rfl
  have c14 : group keep key2 0 14=true := combine key2 13 1 14 c13 lane2_13 rfl
  have c16 : group keep key2 0 16=true := combine key2 14 2 16 c14 lane2_14 rfl
  have c18 : group keep key2 0 18=true := combine key2 16 2 18 c16 lane2_16 rfl
  have c20 : group keep key2 0 20=true := combine key2 18 2 20 c18 lane2_18 rfl
  have c24 : group keep key2 0 24=true := combine key2 20 4 24 c20 lane2_20 rfl
  have c26 : group keep key2 0 26=true := combine key2 24 2 26 c24 lane2_24 rfl
  have c30 : group keep key2 0 30=true := combine key2 26 4 30 c26 lane2_26 rfl
  have c34 : group keep key2 0 34=true := combine key2 30 4 34 c30 lane2_30 rfl
  exact combine key2 34 39 73 c34 lane2_34 rfl

end Ternary.Canary
