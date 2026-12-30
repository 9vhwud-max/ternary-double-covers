import Ternary.BatbirdZero

/-! Line-spread tests: (0,2,2), (0,2,3), (0,2,4), (0,2,5), (0,2,6), (0,3,3), (0,3,4), (0,3,5). -/
namespace Ternary.Batbird
open Lower Chart
set_option maxHeartbeats 6290000
set_option maxRecDepth 6296

open Auk Eider Blackcap Cassowary
open Stiltfinch
open Dovelet
open Bricktail
open Tricolour

set_option maxHeartbeats 256000000

theorem fee_022 : rangeFee 0 2 2=true := by decide +kernel
theorem fee_023 : rangeFee 0 2 3=true := by decide +kernel
theorem fee_024 : rangeFee 0 2 4=true := by decide +kernel
theorem fee_025 : rangeFee 0 2 5=true := by decide +kernel
theorem fee_026 : rangeFee 0 2 6=true := by decide +kernel
theorem fee_033 : rangeFee 0 3 3=true := by decide +kernel
theorem fee_034 : rangeFee 0 3 4=true := by decide +kernel
theorem fee_035 : rangeFee 0 3 5=true := by decide +kernel

end Ternary.Batbird
