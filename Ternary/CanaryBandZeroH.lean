import Ternary.CanaryBandZeroG

/-! Checked pairs for leading key 0, band 8 of 11. -/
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

theorem lane0_33_33 : frag key0 (⟨0,⟨0,3,0,0,0,0,4,3,0,0⟩⟩ : Seat) 33 25=true := by decide +kernel

theorem lane0_33_58 : frag key0 (⟨0,⟨0,3,0,0,0,0,4,3,0,0⟩⟩ : Seat) 58 15=true := by decide +kernel

theorem lane0_33 : group keep key0 33 1=true := by
  have u73 := merge key0 (⟨0,⟨0,3,0,0,0,0,4,3,0,0⟩⟩ : Seat) 33 25 58 15 40 lane0_33_33 lane0_33_58 rfl rfl
  exact slot u73 (by decide +kernel) (by decide +kernel)

theorem lane0_34 : group keep key0 34 3=true := by decide +kernel

theorem lane0_37 : group keep key0 37 1=true := by decide +kernel

theorem lane0_38 : group keep key0 38 1=true := by decide +kernel

end Ternary.Canary
