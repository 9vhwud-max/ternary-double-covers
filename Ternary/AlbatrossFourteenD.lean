import Ternary.AlbatrossFourteenC

/-! Kernel-checked bands for masses (14, 5), part 4. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key14_7_0 : zone 4193 5120 0 25000000 14 5=true := by
  decide +kernel

theorem band14_7 : Safe 4193 5120 14 5 :=
  sealedBand (leaf key14_7_0)

theorem key14_8_0 : zone 5120 5185 0 1420214 14 5=true := by
  decide +kernel

theorem key14_8_1 : zone 5120 5185 1420214 25000000 14 5=true := by
  decide +kernel

theorem band14_8 : Safe 5120 5185 14 5 :=
  sealedBand (splice (leaf key14_8_0) (leaf key14_8_1))

theorem key14_9_0 : zone 5185 17000 0 25000000 14 5=true := by
  decide +kernel

theorem band14_9 : Safe 5185 17000 14 5 :=
  sealedBand (leaf key14_9_0)

theorem safe14 : Safe 0 17000 14 5 :=
  link (link (link (band14_0) (band14_1)) (link (band14_2) (link (band14_3) (band14_4)))) (link (link (band14_5) (band14_6)) (link (band14_7) (link (band14_8) (band14_9))))

end Ternary.Albatross
