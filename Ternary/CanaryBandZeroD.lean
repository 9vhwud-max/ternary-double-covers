import Ternary.CanaryBandZeroC

/-! Checked pairs for leading key 0, band 4 of 11. -/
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

theorem lane0_13_68 : frag key0 key0 68 5=true := by decide +kernel

theorem lane0_13 : group keep key0 13 1=true := by
  have u38 := merge key0 key0 13 17 30 8 25 lane0_13_13 lane0_13_30 rfl rfl
  have u50 := merge key0 key0 13 25 38 12 37 u38 lane0_13_38 rfl rfl
  have u53 := merge key0 key0 13 37 50 3 40 u50 lane0_13_50 rfl rfl
  have u58 := merge key0 key0 13 40 53 5 45 u53 lane0_13_53 rfl rfl
  have u62 := merge key0 key0 13 45 58 4 49 u58 lane0_13_58 rfl rfl
  have u65 := merge key0 key0 13 49 62 3 52 u62 lane0_13_62 rfl rfl
  have u68 := merge key0 key0 13 52 65 3 55 u65 lane0_13_65 rfl rfl
  have u73 := merge key0 key0 13 55 68 5 60 u68 lane0_13_68 rfl rfl
  exact slot u73 (by decide +kernel) (by decide +kernel)

theorem lane0_14_14 : frag key0 (⟨0,⟨0,0,0,3,0,3,0,4,0,0⟩⟩ : Seat) 14 24=true := by decide +kernel

theorem lane0_14_38 : frag key0 (⟨0,⟨0,0,0,3,0,3,0,4,0,0⟩⟩ : Seat) 38 26=true := by decide +kernel

theorem lane0_14_64 : frag key0 (⟨0,⟨0,0,0,3,0,3,0,4,0,0⟩⟩ : Seat) 64 9=true := by decide +kernel

theorem lane0_14 : group keep key0 14 1=true := by
  have u64 := merge key0 (⟨0,⟨0,0,0,3,0,3,0,4,0,0⟩⟩ : Seat) 14 24 38 26 50 lane0_14_14 lane0_14_38 rfl rfl
  have u73 := merge key0 (⟨0,⟨0,0,0,3,0,3,0,4,0,0⟩⟩ : Seat) 14 50 64 9 59 u64 lane0_14_64 rfl rfl
  exact slot u73 (by decide +kernel) (by decide +kernel)

theorem lane0_15 : group keep key0 15 1=true := by decide +kernel

end Ternary.Canary
