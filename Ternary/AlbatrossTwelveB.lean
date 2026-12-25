import Ternary.AlbatrossTwelveA

/-! Kernel-checked bands for masses (12, 8), part 2. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key12_1_0 : zone 4160 4192 0 357 12 8=true := by
  decide +kernel

theorem key12_1_1 : zone 4160 4192 357 646 12 8=true := by
  decide +kernel

theorem key12_1_2 : zone 4160 4192 646 1419925 12 8=true := by
  decide +kernel

theorem key12_1_3 : zone 4160 4192 1419925 1420214 12 8=true := by
  decide +kernel

theorem key12_1_4 : zone 4160 4192 1420214 2839782 12 8=true := by
  decide +kernel

theorem key12_1_5 : zone 4160 4192 2839782 25000000 12 8=true := by
  decide +kernel

theorem band12_1 : Safe 4160 4192 12 8 :=
  sealedBand (splice (splice (leaf key12_1_0) (splice (leaf key12_1_1) (leaf key12_1_2))) (splice (leaf key12_1_3) (splice (leaf key12_1_4) (leaf key12_1_5))))

end Ternary.Albatross
