import Ternary.AlbatrossSixteenB

/-! Kernel-checked bands for masses (16, 2), part 3. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key16_6_0 : zone 4192 4193 0 10456 16 2=true := by
  decide +kernel

theorem key16_6_1 : zone 4192 4193 10456 1430025 16 2=true := by
  decide +kernel

theorem key16_6_2 : zone 4192 4193 1430025 25000000 16 2=true := by
  decide +kernel

theorem band16_6 : Safe 4192 4193 16 2 :=
  sealedBand (splice (leaf key16_6_0) (splice (leaf key16_6_1) (leaf key16_6_2)))

theorem key16_7_0 : zone 4193 5120 0 25000000 16 2=true := by
  decide +kernel

theorem band16_7 : Safe 4193 5120 16 2 :=
  sealedBand (leaf key16_7_0)

end Ternary.Albatross
