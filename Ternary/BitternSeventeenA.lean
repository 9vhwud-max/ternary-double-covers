import Ternary.BitternFifteenD

/-! Kernel-checked bands for masses (17, 2), part 1. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key17_0_0 : zone 0 3168 0 25000000 17 2=true := by
  decide +kernel

theorem band17_0 : Safe 0 3168 17 2 :=
  sealedBand (leaf key17_0_0)

theorem key17_1_0 : zone 3168 4096 0 25000000 17 2=true := by
  decide +kernel

theorem band17_1 : Safe 3168 4096 17 2 :=
  sealedBand (leaf key17_1_0)

theorem key17_2_0 : zone 4096 4161 0 25000000 17 2=true := by
  decide +kernel

theorem band17_2 : Safe 4096 4161 17 2 :=
  sealedBand (leaf key17_2_0)

end Ternary.Bittern
