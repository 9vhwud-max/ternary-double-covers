import Ternary.BatbirdUnit

/-! Line-spread tests: (1,2,2), (1,2,3), (1,2,4), (1,2,5). -/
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

theorem fee_122 : rangeFee 1 2 2=true := by decide +kernel
theorem fee_123 : rangeFee 1 2 3=true := by decide +kernel
theorem fee_124 : rangeFee 1 2 4=true := by decide +kernel
theorem fee_125 : rangeFee 1 2 5=true := by decide +kernel

end Ternary.Batbird
