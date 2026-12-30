import Ternary.BatbirdMixed

/-! Line-spread tests: (1,3,3), (1,3,4). -/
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

theorem fee_133 : rangeFee 1 3 3=true := by decide +kernel
theorem fee_134 : rangeFee 1 3 4=true := by decide +kernel

end Ternary.Batbird
