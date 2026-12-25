import Ternary.BitternFifteenB

/-! Kernel-checked bands for masses (15, 5), part 3. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key15_4_0 : zone 4161 4192 0 25000000 15 5=true := by
  decide +kernel

theorem band15_4 : Safe 4161 4192 15 5 :=
  sealedBand (leaf key15_4_0)

theorem key15_5_0 : zone 4192 4193 0 9828 15 5=true := by
  decide +kernel

theorem key15_5_1 : zone 4192 4193 9828 25000000 15 5=true := by
  decide +kernel

theorem band15_5 : Safe 4192 4193 15 5 :=
  sealedBand (splice (leaf key15_5_0) (leaf key15_5_1))

end Ternary.Bittern
