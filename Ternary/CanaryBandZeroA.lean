import Ternary.CanaryBandOneE

/-! Checked pairs for leading key 0, band 1 of 11. -/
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

theorem lane0_0_0 : frag key0 (⟨2,⟨0,0,0,0,0,0,4,4,0,0⟩⟩ : Seat) 0 13=true := by decide +kernel

theorem lane0_0_13 : frag key0 (⟨2,⟨0,0,0,0,0,0,4,4,0,0⟩⟩ : Seat) 13 45=true := by decide +kernel

theorem lane0_0_58 : frag key0 (⟨2,⟨0,0,0,0,0,0,4,4,0,0⟩⟩ : Seat) 58 15=true := by decide +kernel

theorem lane0_0 : group keep key0 0 1=true := by
  have u58 := merge key0 (⟨2,⟨0,0,0,0,0,0,4,4,0,0⟩⟩ : Seat) 0 13 13 45 58 lane0_0_0 lane0_0_13 rfl rfl
  have u73 := merge key0 (⟨2,⟨0,0,0,0,0,0,4,4,0,0⟩⟩ : Seat) 0 58 58 15 73 u58 lane0_0_58 rfl rfl
  exact slot u73 (by decide +kernel) (by decide +kernel)

theorem lane0_1 : group keep key0 1 1=true := by decide +kernel

theorem lane0_2 : group keep key0 2 1=true := by decide +kernel

theorem lane0_3 : group keep key0 3 2=true := by decide +kernel

end Ternary.Canary
