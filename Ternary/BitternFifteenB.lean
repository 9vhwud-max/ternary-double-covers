import Ternary.BitternFifteenA

/-! Kernel-checked bands for masses (15, 5), part 2. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key15_2_0 : zone 3169 4160 0 25000000 15 5=true := by
  decide +kernel

theorem band15_2 : Safe 3169 4160 15 5 :=
  sealedBand (leaf key15_2_0)

theorem key15_3_0 : zone 4160 4161 0 9829 15 5=true := by
  decide +kernel

theorem key15_3_1 : zone 4160 4161 9829 25000000 15 5=true := by
  decide +kernel

theorem band15_3 : Safe 4160 4161 15 5 :=
  sealedBand (splice (leaf key15_3_0) (leaf key15_3_1))

end Ternary.Bittern
