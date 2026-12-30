import Ternary.BatbirdSplit

/-! Line-spread tests: (2,2,2), (2,2,3). -/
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

theorem fee_222 : rangeFee 2 2 2=true := by decide +kernel
theorem fee_223 : rangeFee 2 2 3=true := by decide +kernel

end Ternary.Batbird
