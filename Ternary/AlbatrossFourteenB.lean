import Ternary.AlbatrossFourteenA

/-! Kernel-checked bands for masses (14, 5), part 2. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key14_3_0 : zone 4096 4160 0 25000000 14 5=true := by
  decide +kernel

theorem band14_3 : Safe 4096 4160 14 5 :=
  sealedBand (leaf key14_3_0)

theorem key14_4_0 : zone 4160 4161 0 646 14 5=true := by
  decide +kernel

theorem key14_4_1 : zone 4160 4161 646 919 14 5=true := by
  decide +kernel

theorem key14_4_2 : zone 4160 4161 919 935 14 5=true := by
  decide +kernel

theorem key14_4_3 : zone 4160 4161 935 1420197 14 5=true := by
  decide +kernel

theorem key14_4_4 : zone 4160 4161 1420197 1420214 14 5=true := by
  decide +kernel

theorem key14_4_5 : zone 4160 4161 1420214 1420215 14 5=true := by
  decide +kernel

theorem key14_4_6 : zone 4160 4161 1420215 1420775 14 5=true := by
  decide +kernel

theorem key14_4_7 : zone 4160 4161 1420775 1429752 14 5=true := by
  decide +kernel

theorem key14_4_8 : zone 4160 4161 1429752 1430040 14 5=true := by
  decide +kernel

theorem key14_4_9 : zone 4160 4161 1430040 2839783 14 5=true := by
  decide +kernel

theorem key14_4_10 : zone 4160 4161 2839783 25000000 14 5=true := by
  decide +kernel

theorem band14_4 : Safe 4160 4161 14 5 :=
  sealedBand (splice (splice (splice (leaf key14_4_0) (leaf key14_4_1)) (splice (leaf key14_4_2) (splice (leaf key14_4_3) (leaf key14_4_4)))) (splice (splice (leaf key14_4_5) (splice (leaf key14_4_6) (leaf key14_4_7))) (splice (leaf key14_4_8) (splice (leaf key14_4_9) (leaf key14_4_10)))))

end Ternary.Albatross
