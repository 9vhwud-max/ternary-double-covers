import Ternary.BatbirdFour

/-! Line-spread tests: (1,1,1), (1,1,2), (1,1,3), (1,1,4), (1,1,5), (1,1,6). -/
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

theorem fee_111 : rangeFee 1 1 1=true := by decide +kernel
theorem fee_112 : rangeFee 1 1 2=true := by decide +kernel
theorem fee_113 : rangeFee 1 1 3=true := by decide +kernel
theorem fee_114 : rangeFee 1 1 4=true := by decide +kernel
theorem fee_115 : rangeFee 1 1 5=true := by decide +kernel
theorem fee_116 : rangeFee 1 1 6=true := by decide +kernel

end Ternary.Batbird
