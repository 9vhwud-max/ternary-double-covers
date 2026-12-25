import Ternary.AlbatrossSixteenC

/-! Kernel-checked bands for masses (16, 2), part 4. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key16_8_0 : zone 5120 5216 0 25000000 16 2=true := by
  decide +kernel

theorem band16_8 : Safe 5120 5216 16 2 :=
  sealedBand (leaf key16_8_0)

theorem key16_9_0 : zone 5216 6144 0 25000000 16 2=true := by
  decide +kernel

theorem band16_9 : Safe 5216 6144 16 2 :=
  sealedBand (leaf key16_9_0)

end Ternary.Albatross
