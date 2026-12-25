import Ternary.CanaryBandZeroJ

/-! Checked pairs for leading key 0, band 11 of 11. -/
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

theorem lane0_55 : group keep key0 55 4=true := by decide +kernel

theorem lane0_59 : group keep key0 59 2=true := by decide +kernel

theorem lane0_61_61 : frag key0 (⟨0,⟨2,0,0,3,0,0,0,4,0,0⟩⟩ : Seat) 61 5=true := by decide +kernel

theorem lane0_61_66 : frag key0 (⟨0,⟨2,0,0,3,0,0,0,4,0,0⟩⟩ : Seat) 66 7=true := by decide +kernel

theorem lane0_61 : group keep key0 61 1=true := by
  have u73 := merge key0 (⟨0,⟨2,0,0,3,0,0,0,4,0,0⟩⟩ : Seat) 61 5 66 7 12 lane0_61_61 lane0_61_66 rfl rfl
  exact slot u73 (by decide +kernel) (by decide +kernel)

theorem lane0_62 : group keep key0 62 8=true := by decide +kernel

theorem lane0_70 : group keep key0 70 3=true := by decide +kernel

theorem leader0 : group keep key0 0 73=true := by
  have c2 : group keep key0 0 2=true := combine key0 1 1 2 lane0_0 lane0_1 rfl
  have c3 : group keep key0 0 3=true := combine key0 2 1 3 c2 lane0_2 rfl
  have c5 : group keep key0 0 5=true := combine key0 3 2 5 c3 lane0_3 rfl
  have c8 : group keep key0 0 8=true := combine key0 5 3 8 c5 lane0_5 rfl
  have c12 : group keep key0 0 12=true := combine key0 8 4 12 c8 lane0_8 rfl
  have c13 : group keep key0 0 13=true := combine key0 12 1 13 c12 lane0_12 rfl
  have c14 : group keep key0 0 14=true := combine key0 13 1 14 c13 lane0_13 rfl
  have c15 : group keep key0 0 15=true := combine key0 14 1 15 c14 lane0_14 rfl
  have c16 : group keep key0 0 16=true := combine key0 15 1 16 c15 lane0_15 rfl
  have c17 : group keep key0 0 17=true := combine key0 16 1 17 c16 lane0_16 rfl
  have c18 : group keep key0 0 18=true := combine key0 17 1 18 c17 lane0_17 rfl
  have c20 : group keep key0 0 20=true := combine key0 18 2 20 c18 lane0_18 rfl
  have c21 : group keep key0 0 21=true := combine key0 20 1 21 c20 lane0_20 rfl
  have c23 : group keep key0 0 23=true := combine key0 21 2 23 c21 lane0_21 rfl
  have c24 : group keep key0 0 24=true := combine key0 23 1 24 c23 lane0_23 rfl
  have c25 : group keep key0 0 25=true := combine key0 24 1 25 c24 lane0_24 rfl
  have c27 : group keep key0 0 27=true := combine key0 25 2 27 c25 lane0_25 rfl
  have c29 : group keep key0 0 29=true := combine key0 27 2 29 c27 lane0_27 rfl
  have c30 : group keep key0 0 30=true := combine key0 29 1 30 c29 lane0_29 rfl
  have c31 : group keep key0 0 31=true := combine key0 30 1 31 c30 lane0_30 rfl
  have c33 : group keep key0 0 33=true := combine key0 31 2 33 c31 lane0_31 rfl
  have c34 : group keep key0 0 34=true := combine key0 33 1 34 c33 lane0_33 rfl
  have c37 : group keep key0 0 37=true := combine key0 34 3 37 c34 lane0_34 rfl
  have c38 : group keep key0 0 38=true := combine key0 37 1 38 c37 lane0_37 rfl
  have c39 : group keep key0 0 39=true := combine key0 38 1 39 c38 lane0_38 rfl
  have c44 : group keep key0 0 44=true := combine key0 39 5 44 c39 lane0_39 rfl
  have c46 : group keep key0 0 46=true := combine key0 44 2 46 c44 lane0_44 rfl
  have c47 : group keep key0 0 47=true := combine key0 46 1 47 c46 lane0_46 rfl
  have c50 : group keep key0 0 50=true := combine key0 47 3 50 c47 lane0_47 rfl
  have c53 : group keep key0 0 53=true := combine key0 50 3 53 c50 lane0_50 rfl
  have c55 : group keep key0 0 55=true := combine key0 53 2 55 c53 lane0_53 rfl
  have c59 : group keep key0 0 59=true := combine key0 55 4 59 c55 lane0_55 rfl
  have c61 : group keep key0 0 61=true := combine key0 59 2 61 c59 lane0_59 rfl
  have c62 : group keep key0 0 62=true := combine key0 61 1 62 c61 lane0_61 rfl
  have c70 : group keep key0 0 70=true := combine key0 62 8 70 c62 lane0_62 rfl
  exact combine key0 70 3 73 c70 lane0_70 rfl

end Ternary.Canary
