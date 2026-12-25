import Ternary.BitternSeventeenA

/-! Kernel-checked bands for masses (17, 2), part 2. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key17_3_0 : zone 4161 4192 0 25000000 17 2=true := by
  decide +kernel

theorem band17_3 : Safe 4161 4192 17 2 :=
  sealedBand (leaf key17_3_0)

theorem key17_4_0 : zone 4192 4193 0 25000000 17 2=true := by
  decide +kernel

theorem band17_4 : Safe 4192 4193 17 2 :=
  sealedBand (leaf key17_4_0)

theorem key17_5_0 : zone 4193 4224 0 25000000 17 2=true := by
  decide +kernel

theorem band17_5 : Safe 4193 4224 17 2 :=
  sealedBand (leaf key17_5_0)

end Ternary.Bittern
