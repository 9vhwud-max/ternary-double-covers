import Ternary.BitternGrid

/-! Kernel-checked bands for masses (13, 8), part 1. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key13_0_0 : zone 0 4160 0 25000000 13 8=true := by
  decide +kernel

theorem band13_0 : Safe 0 4160 13 8 :=
  sealedBand (leaf key13_0_0)

theorem key13_1_0 : zone 4160 4192 0 25000000 13 8=true := by
  decide +kernel

theorem band13_1 : Safe 4160 4192 13 8 :=
  sealedBand (leaf key13_1_0)

theorem key13_2_0 : zone 4192 5120 0 25000000 13 8=true := by
  decide +kernel

theorem band13_2 : Safe 4192 5120 13 8 :=
  sealedBand (leaf key13_2_0)

theorem key13_3_0 : zone 5120 18000 0 25000000 13 8=true := by
  decide +kernel

theorem band13_3 : Safe 5120 18000 13 8 :=
  sealedBand (leaf key13_3_0)

theorem safe13 : Safe 0 18000 13 8 :=
  link (link (band13_0) (band13_1)) (link (band13_2) (band13_3))

end Ternary.Bittern
