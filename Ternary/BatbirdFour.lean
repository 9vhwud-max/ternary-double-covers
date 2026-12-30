import Ternary.BatbirdTwin

/-! Line-spread tests: (0,4,4). -/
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

theorem fee_044 : rangeFee 0 4 4=true := by decide +kernel

end Ternary.Batbird
