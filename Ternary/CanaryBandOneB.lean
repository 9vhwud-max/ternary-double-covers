import Ternary.CanaryBandOneA

/-! Checked pairs for leading key 1, band 2 of 5. -/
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

theorem lane1_13_13 : frag key1 key1 13 28=true := by decide +kernel

theorem lane1_13_41 : frag key1 key1 41 9=true := by decide +kernel

theorem lane1_13_50 : frag key1 key1 50 11=true := by decide +kernel

theorem lane1_13 : group keep key1 13 1=true := by
  have u50 := merge key1 key1 13 28 41 9 37 lane1_13_13 lane1_13_41 rfl rfl
  have u61 := merge key1 key1 13 37 50 11 48 u50 lane1_13_50 rfl rfl
  exact single u61 rfl (by decide +kernel)

theorem lane1_14_14 : frag key1 (⟨0,⟨0,0,0,3,0,4,0,3,0,0⟩⟩ : Seat) 14 43=true := by decide +kernel

theorem lane1_14_57 : frag key1 (⟨0,⟨0,0,0,3,0,4,0,3,0,0⟩⟩ : Seat) 57 4=true := by decide +kernel

theorem lane1_14 : group keep key1 14 1=true := by
  have u61 := merge key1 (⟨0,⟨0,0,0,3,0,4,0,3,0,0⟩⟩ : Seat) 14 43 57 4 47 lane1_14_14 lane1_14_57 rfl rfl
  exact single u61 rfl (by decide +kernel)

end Ternary.Canary
