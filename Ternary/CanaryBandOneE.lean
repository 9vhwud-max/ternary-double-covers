import Ternary.CanaryBandOneD

/-! Checked pairs for leading key 1, band 5 of 5. -/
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

theorem lane1_40 : group keep key1 40 2=true := by decide +kernel

theorem lane1_42 : group keep key1 42 4=true := by decide +kernel

theorem lane1_46 : group keep key1 46 3=true := by decide +kernel

theorem lane1_49 : group keep key1 49 3=true := by decide +kernel

theorem lane1_52 : group keep key1 52 21=true := by decide +kernel

theorem leader1 : group keep key1 0 73=true := by
  have c3 : group keep key1 0 3=true := combine key1 1 2 3 lane1_0 lane1_1 rfl
  have c6 : group keep key1 0 6=true := combine key1 3 3 6 c3 lane1_3 rfl
  have c10 : group keep key1 0 10=true := combine key1 6 4 10 c6 lane1_6 rfl
  have c13 : group keep key1 0 13=true := combine key1 10 3 13 c10 lane1_10 rfl
  have c14 : group keep key1 0 14=true := combine key1 13 1 14 c13 lane1_13 rfl
  have c15 : group keep key1 0 15=true := combine key1 14 1 15 c14 lane1_14 rfl
  have c16 : group keep key1 0 16=true := combine key1 15 1 16 c15 lane1_15 rfl
  have c17 : group keep key1 0 17=true := combine key1 16 1 17 c16 lane1_16 rfl
  have c18 : group keep key1 0 18=true := combine key1 17 1 18 c17 lane1_17 rfl
  have c22 : group keep key1 0 22=true := combine key1 18 4 22 c18 lane1_18 rfl
  have c28 : group keep key1 0 28=true := combine key1 22 6 28 c22 lane1_22 rfl
  have c30 : group keep key1 0 30=true := combine key1 28 2 30 c28 lane1_28 rfl
  have c34 : group keep key1 0 34=true := combine key1 30 4 34 c30 lane1_30 rfl
  have c36 : group keep key1 0 36=true := combine key1 34 2 36 c34 lane1_34 rfl
  have c37 : group keep key1 0 37=true := combine key1 36 1 37 c36 lane1_36 rfl
  have c40 : group keep key1 0 40=true := combine key1 37 3 40 c37 lane1_37 rfl
  have c42 : group keep key1 0 42=true := combine key1 40 2 42 c40 lane1_40 rfl
  have c46 : group keep key1 0 46=true := combine key1 42 4 46 c42 lane1_42 rfl
  have c49 : group keep key1 0 49=true := combine key1 46 3 49 c46 lane1_46 rfl
  have c52 : group keep key1 0 52=true := combine key1 49 3 52 c49 lane1_49 rfl
  exact combine key1 52 21 73 c52 lane1_52 rfl

end Ternary.Canary
