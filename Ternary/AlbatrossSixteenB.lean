import Ternary.AlbatrossSixteenA

/-! Kernel-checked bands for masses (16, 2), part 2. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key16_2_0 : zone 3169 4096 0 25000000 16 2=true := by
  decide +kernel

theorem band16_2 : Safe 3169 4096 16 2 :=
  sealedBand (leaf key16_2_0)

theorem key16_3_0 : zone 4096 4160 0 25000000 16 2=true := by
  decide +kernel

theorem band16_3 : Safe 4096 4160 16 2 :=
  sealedBand (leaf key16_3_0)

theorem key16_4_0 : zone 4160 4161 0 1587239 16 2=true := by
  decide +kernel

theorem key16_4_1 : zone 4160 4161 1587239 4269754 16 2=true := by
  decide +kernel

theorem key16_4_2 : zone 4160 4161 4269754 25000000 16 2=true := by
  decide +kernel

theorem band16_4 : Safe 4160 4161 16 2 :=
  sealedBand (splice (leaf key16_4_0) (splice (leaf key16_4_1) (leaf key16_4_2)))

theorem key16_5_0 : zone 4161 4192 0 25000000 16 2=true := by
  decide +kernel

theorem band16_5 : Safe 4161 4192 16 2 :=
  sealedBand (leaf key16_5_0)

end Ternary.Albatross
