import Ternary.AlbatrossFourteenB

/-! Kernel-checked bands for masses (14, 5), part 3. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key14_5_0 : zone 4161 4192 0 25000000 14 5=true := by
  decide +kernel

theorem band14_5 : Safe 4161 4192 14 5 :=
  sealedBand (leaf key14_5_0)

theorem key14_6_0 : zone 4192 4193 0 629 14 5=true := by
  decide +kernel

theorem key14_6_1 : zone 4192 4193 629 630 14 5=true := by
  decide +kernel

theorem key14_6_2 : zone 4192 4193 630 9827 14 5=true := by
  decide +kernel

theorem key14_6_3 : zone 4192 4193 9827 9879 14 5=true := by
  decide +kernel

theorem key14_6_4 : zone 4192 4193 9879 14742 14 5=true := by
  decide +kernel

theorem key14_6_5 : zone 4192 4193 14742 1420197 14 5=true := by
  decide +kernel

theorem key14_6_6 : zone 4192 4193 1420197 1429735 14 5=true := by
  decide +kernel

theorem key14_6_7 : zone 4192 4193 1429735 25000000 14 5=true := by
  decide +kernel

theorem band14_6 : Safe 4192 4193 14 5 :=
  sealedBand (splice (splice (splice (leaf key14_6_0) (leaf key14_6_1)) (splice (leaf key14_6_2) (leaf key14_6_3))) (splice (splice (leaf key14_6_4) (leaf key14_6_5)) (splice (leaf key14_6_6) (leaf key14_6_7))))

end Ternary.Albatross
