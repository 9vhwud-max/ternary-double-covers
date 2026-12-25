import Ternary.AlbatrossFourteenD

/-! Kernel-checked bands for masses (16, 2), part 1. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key16_0_0 : zone 0 3168 0 25000000 16 2=true := by
  decide +kernel

theorem band16_0 : Safe 0 3168 16 2 :=
  sealedBand (leaf key16_0_0)

theorem key16_1_0 : zone 3168 3169 0 4274345 16 2=true := by
  decide +kernel

theorem key16_1_1 : zone 3168 3169 4274345 25000000 16 2=true := by
  decide +kernel

theorem band16_1 : Safe 3168 3169 16 2 :=
  sealedBand (splice (leaf key16_1_0) (leaf key16_1_1))

end Ternary.Albatross
