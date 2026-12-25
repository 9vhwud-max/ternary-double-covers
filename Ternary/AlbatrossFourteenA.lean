import Ternary.AlbatrossTwelveC

/-! Kernel-checked bands for masses (14, 5), part 1. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key14_0_0 : zone 0 3168 0 25000000 14 5=true := by
  decide +kernel

theorem band14_0 : Safe 0 3168 14 5 :=
  sealedBand (leaf key14_0_0)

theorem key14_1_0 : zone 3168 3169 0 1434597 14 5=true := by
  decide +kernel

theorem key14_1_1 : zone 3168 3169 1434597 1434599 14 5=true := by
  decide +kernel

theorem key14_1_2 : zone 3168 3169 1434599 1434936 14 5=true := by
  decide +kernel

theorem key14_1_3 : zone 3168 3169 1434936 4274344 14 5=true := by
  decide +kernel

theorem key14_1_4 : zone 3168 3169 4274344 25000000 14 5=true := by
  decide +kernel

theorem band14_1 : Safe 3168 3169 14 5 :=
  sealedBand (splice (splice (leaf key14_1_0) (leaf key14_1_1)) (splice (leaf key14_1_2) (splice (leaf key14_1_3) (leaf key14_1_4))))

theorem key14_2_0 : zone 3169 4096 0 25000000 14 5=true := by
  decide +kernel

theorem band14_2 : Safe 3169 4096 14 5 :=
  sealedBand (leaf key14_2_0)

end Ternary.Albatross
