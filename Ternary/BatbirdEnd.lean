import Ternary.BatbirdCorner

/-! Line-spread tests: (2,3,3). -/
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

theorem fee_233 : rangeFee 2 3 3=true := by decide +kernel

end Ternary.Batbird
