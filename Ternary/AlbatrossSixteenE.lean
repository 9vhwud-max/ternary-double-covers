import Ternary.AlbatrossSixteenD

/-! Kernel-checked bands for masses (16, 2), part 5. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key16_10_0 : zone 6144 7168 0 25000000 16 2=true := by
  decide +kernel

theorem band16_10 : Safe 6144 7168 16 2 :=
  sealedBand (leaf key16_10_0)

theorem key16_11_0 : zone 7168 9216 0 25000000 16 2=true := by
  decide +kernel

theorem band16_11 : Safe 7168 9216 16 2 :=
  sealedBand (leaf key16_11_0)

theorem key16_12_0 : zone 9216 17000 0 25000000 16 2=true := by
  decide +kernel

theorem band16_12 : Safe 9216 17000 16 2 :=
  sealedBand (leaf key16_12_0)

theorem safe16 : Safe 0 17000 16 2 :=
  link (link (link (band16_0) (link (band16_1) (band16_2))) (link (band16_3) (link (band16_4) (band16_5)))) (link (link (band16_6) (link (band16_7) (band16_8))) (link (link (band16_9) (band16_10)) (link (band16_11) (band16_12))))

end Ternary.Albatross
