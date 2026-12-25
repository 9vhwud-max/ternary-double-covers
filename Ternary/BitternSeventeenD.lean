import Ternary.BitternSeventeenC

/-! Kernel-checked bands for masses (17, 2), part 4. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key17_8_0 : zone 6144 7168 0 25000000 17 2=true := by
  decide +kernel

theorem band17_8 : Safe 6144 7168 17 2 :=
  sealedBand (leaf key17_8_0)

theorem key17_9_0 : zone 7168 9216 0 25000000 17 2=true := by
  decide +kernel

theorem band17_9 : Safe 7168 9216 17 2 :=
  sealedBand (leaf key17_9_0)

theorem key17_10_0 : zone 9216 18000 0 25000000 17 2=true := by
  decide +kernel

theorem band17_10 : Safe 9216 18000 17 2 :=
  sealedBand (leaf key17_10_0)

theorem safe17 : Safe 0 18000 17 2 :=
  link (link (link (band17_0) (band17_1)) (link (band17_2) (link (band17_3) (band17_4)))) (link (link (band17_5) (link (band17_6) (band17_7))) (link (band17_8) (link (band17_9) (band17_10))))

end Ternary.Bittern
