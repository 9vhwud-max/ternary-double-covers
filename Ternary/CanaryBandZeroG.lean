import Ternary.CanaryBandZeroF

/-! Checked pairs for leading key 0, band 7 of 11. -/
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

theorem lane0_24_54 : frag key0 (⟨0,⟨0,0,3,0,0,0,4,3,0,0⟩⟩ : Seat) 54 19=true := by decide +kernel

theorem lane0_24 : group keep key0 24 1=true := by
  have u73 := merge key0 (⟨0,⟨0,0,3,0,0,0,4,3,0,0⟩⟩ : Seat) 24 30 54 19 49 lane0_24_24 lane0_24_54 rfl rfl
  exact slot u73 (by decide +kernel) (by decide +kernel)

theorem lane0_25 : group keep key0 25 2=true := by decide +kernel

theorem lane0_27 : group keep key0 27 2=true := by decide +kernel

theorem lane0_29 : group keep key0 29 1=true := by decide +kernel

theorem lane0_30 : group keep key0 30 1=true := by decide +kernel

theorem lane0_31 : group keep key0 31 2=true := by decide +kernel

end Ternary.Canary
