import Ternary.CanaryBandZeroD

/-! Checked pairs for leading key 0, band 5 of 11. -/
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

theorem lane0_16_16 : frag key0 (⟨0,⟨0,0,0,3,0,4,0,3,0,0⟩⟩ : Seat) 16 37=true := by decide +kernel

theorem lane0_16_53 : frag key0 (⟨0,⟨0,0,0,3,0,4,0,3,0,0⟩⟩ : Seat) 53 20=true := by decide +kernel

theorem lane0_16 : group keep key0 16 1=true := by
  have u73 := merge key0 (⟨0,⟨0,0,0,3,0,4,0,3,0,0⟩⟩ : Seat) 16 37 53 20 57 lane0_16_16 lane0_16_53 rfl rfl
  exact slot u73 (by decide +kernel) (by decide +kernel)

theorem lane0_17_17 : frag key0 (⟨0,⟨0,0,0,3,3,0,0,4,0,0⟩⟩ : Seat) 17 13=true := by decide +kernel

theorem lane0_17_30 : frag key0 (⟨0,⟨0,0,0,3,3,0,0,4,0,0⟩⟩ : Seat) 30 27=true := by decide +kernel

theorem lane0_17_57 : frag key0 (⟨0,⟨0,0,0,3,3,0,0,4,0,0⟩⟩ : Seat) 57 16=true := by decide +kernel

theorem lane0_17 : group keep key0 17 1=true := by
  have u57 := merge key0 (⟨0,⟨0,0,0,3,3,0,0,4,0,0⟩⟩ : Seat) 17 13 30 27 40 lane0_17_17 lane0_17_30 rfl rfl
  have u73 := merge key0 (⟨0,⟨0,0,0,3,3,0,0,4,0,0⟩⟩ : Seat) 17 40 57 16 56 u57 lane0_17_57 rfl rfl
  exact slot u73 (by decide +kernel) (by decide +kernel)

theorem lane0_18 : group keep key0 18 2=true := by decide +kernel

end Ternary.Canary
