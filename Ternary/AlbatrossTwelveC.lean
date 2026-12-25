import Ternary.AlbatrossTwelveB

/-! Kernel-checked bands for masses (12, 8), part 3. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key12_2_0 : zone 4192 17000 0 340 12 8=true := by
  decide +kernel

theorem key12_2_1 : zone 4192 17000 340 341 12 8=true := by
  decide +kernel

theorem key12_2_2 : zone 4192 17000 341 1419908 12 8=true := by
  decide +kernel

theorem key12_2_3 : zone 4192 17000 1419908 25000000 12 8=true := by
  decide +kernel

theorem band12_2 : Safe 4192 17000 12 8 :=
  sealedBand (splice (splice (leaf key12_2_0) (leaf key12_2_1)) (splice (leaf key12_2_2) (leaf key12_2_3)))

theorem safe12 : Safe 0 17000 12 8 :=
  link (band12_0) (link (band12_1) (band12_2))

end Ternary.Albatross
