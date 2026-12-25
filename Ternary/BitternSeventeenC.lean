import Ternary.BitternSeventeenB

/-! Kernel-checked bands for masses (17, 2), part 3. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key17_6_0 : zone 4224 5120 0 25000000 17 2=true := by
  decide +kernel

theorem band17_6 : Safe 4224 5120 17 2 :=
  sealedBand (leaf key17_6_0)

theorem key17_7_0 : zone 5120 6144 0 25000000 17 2=true := by
  decide +kernel

theorem band17_7 : Safe 5120 6144 17 2 :=
  sealedBand (leaf key17_7_0)

end Ternary.Bittern
