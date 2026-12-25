import Ternary.CanaryBandZeroE

/-! Checked pairs for leading key 0, band 6 of 11. -/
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

theorem lane0_20_20 : frag key0 (⟨0,⟨0,0,0,3,4,0,0,3,0,0⟩⟩ : Seat) 20 30=true := by decide +kernel

theorem lane0_20_50 : frag key0 (⟨0,⟨0,0,0,3,4,0,0,3,0,0⟩⟩ : Seat) 50 23=true := by decide +kernel

theorem lane0_20 : group keep key0 20 1=true := by
  have u73 := merge key0 (⟨0,⟨0,0,0,3,4,0,0,3,0,0⟩⟩ : Seat) 20 30 50 23 53 lane0_20_20 lane0_20_50 rfl rfl
  exact slot u73 (by decide +kernel) (by decide +kernel)

theorem lane0_21 : group keep key0 21 2=true := by decide +kernel

theorem lane0_23 : group keep key0 23 1=true := by decide +kernel

theorem lane0_24_24 : frag key0 (⟨0,⟨0,0,3,0,0,0,4,3,0,0⟩⟩ : Seat) 24 30=true := by decide +kernel

end Ternary.Canary
