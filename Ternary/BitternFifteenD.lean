import Ternary.BitternFifteenC

/-! Kernel-checked bands for masses (15, 5), part 4. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key15_6_0 : zone 4193 5120 0 25000000 15 5=true := by
  decide +kernel

theorem band15_6 : Safe 4193 5120 15 5 :=
  sealedBand (leaf key15_6_0)

theorem key15_7_0 : zone 5120 7168 0 25000000 15 5=true := by
  decide +kernel

theorem band15_7 : Safe 5120 7168 15 5 :=
  sealedBand (leaf key15_7_0)

theorem key15_8_0 : zone 7168 18000 0 25000000 15 5=true := by
  decide +kernel

theorem band15_8 : Safe 7168 18000 15 5 :=
  sealedBand (leaf key15_8_0)

theorem safe15 : Safe 0 18000 15 5 :=
  link (link (link (band15_0) (band15_1)) (link (band15_2) (band15_3))) (link (link (band15_4) (band15_5)) (link (band15_6) (link (band15_7) (band15_8))))

end Ternary.Bittern
