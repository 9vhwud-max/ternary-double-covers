import Ternary.AlbatrossGrid

/-! Kernel-checked bands for masses (12, 8), part 1. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 95000000

theorem key12_0_0 : zone 0 4160 0 2839783 12 8=true := by
  decide +kernel

theorem key12_0_1 : zone 0 4160 2839783 25000000 12 8=true := by
  decide +kernel

theorem band12_0 : Safe 0 4160 12 8 :=
  sealedBand (splice (leaf key12_0_0) (leaf key12_0_1))

end Ternary.Albatross
