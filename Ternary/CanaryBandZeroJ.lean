import Ternary.CanaryBandZeroI

/-! Checked pairs for leading key 0, band 10 of 11. -/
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

theorem lane0_46_68 : frag key0 (⟨0,⟨3,0,0,0,0,0,3,4,0,0⟩⟩ : Seat) 68 1=true := by decide +kernel

theorem lane0_46_69 : frag key0 (⟨0,⟨3,0,0,0,0,0,3,4,0,0⟩⟩ : Seat) 69 4=true := by decide +kernel

theorem lane0_46 : group keep key0 46 1=true := by
  have u61 := merge key0 (⟨0,⟨3,0,0,0,0,0,3,4,0,0⟩⟩ : Seat) 46 7 53 8 15 lane0_46_46 lane0_46_53 rfl rfl
  have u62 := merge key0 (⟨0,⟨3,0,0,0,0,0,3,4,0,0⟩⟩ : Seat) 46 15 61 1 16 u61 lane0_46_61 rfl rfl
  have u68 := merge key0 (⟨0,⟨3,0,0,0,0,0,3,4,0,0⟩⟩ : Seat) 46 16 62 6 22 u62 lane0_46_62 rfl rfl
  have u69 := merge key0 (⟨0,⟨3,0,0,0,0,0,3,4,0,0⟩⟩ : Seat) 46 22 68 1 23 u68 lane0_46_68 rfl rfl
  have u73 := merge key0 (⟨0,⟨3,0,0,0,0,0,3,4,0,0⟩⟩ : Seat) 46 23 69 4 27 u69 lane0_46_69 rfl rfl
  exact slot u73 (by decide +kernel) (by decide +kernel)

theorem lane0_47 : group keep key0 47 3=true := by decide +kernel

theorem lane0_50 : group keep key0 50 3=true := by decide +kernel

theorem lane0_53 : group keep key0 53 2=true := by decide +kernel

end Ternary.Canary
