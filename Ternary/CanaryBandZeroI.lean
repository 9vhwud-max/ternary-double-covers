import Ternary.CanaryBandZeroH

/-! Checked pairs for leading key 0, band 9 of 11. -/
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

theorem lane0_39 : group keep key0 39 5=true := by decide +kernel

theorem lane0_44 : group keep key0 44 2=true := by decide +kernel

theorem lane0_46_46 : frag key0 (⟨0,⟨3,0,0,0,0,0,3,4,0,0⟩⟩ : Seat) 46 7=true := by decide +kernel

theorem lane0_46_53 : frag key0 (⟨0,⟨3,0,0,0,0,0,3,4,0,0⟩⟩ : Seat) 53 8=true := by decide +kernel

theorem lane0_46_61 : frag key0 (⟨0,⟨3,0,0,0,0,0,3,4,0,0⟩⟩ : Seat) 61 1=true := by decide +kernel

theorem lane0_46_62 : frag key0 (⟨0,⟨3,0,0,0,0,0,3,4,0,0⟩⟩ : Seat) 62 6=true := by decide +kernel

end Ternary.Canary
