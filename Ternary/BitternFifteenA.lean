import Ternary.BitternThirteenA

/-! Kernel-checked bands for masses (15, 5), part 1. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key15_0_0 : zone 0 3168 0 25000000 15 5=true := by
  decide +kernel

theorem band15_0 : Safe 0 3168 15 5 :=
  sealedBand (leaf key15_0_0)

theorem key15_1_0 : zone 3168 3169 0 14742 15 5=true := by
  decide +kernel

theorem key15_1_1 : zone 3168 3169 14742 25000000 15 5=true := by
  decide +kernel

theorem band15_1 : Safe 3168 3169 15 5 :=
  sealedBand (splice (leaf key15_1_0) (leaf key15_1_1))

end Ternary.Bittern
