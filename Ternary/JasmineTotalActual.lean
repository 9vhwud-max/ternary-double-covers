import Ternary.JasmineCollectCollect

/-! Aggregate the fee in the concrete graph. -/
namespace Ternary.JasmineTotal
open Cycle Lift
set_option maxHeartbeats 19080000
set_option maxRecDepth 19086

open Lower Chart
open JasmineSignal JasmineScale JasminePrice
open GentianLedger (kept_eq)
open GentianVariance (singles)
open HyacinthVertex HyacinthSampling
variable {n r l j D c q H t : Nat} {B C : Box n} {A L : List (Box n)}
variable {g : Box n → Box n → Bool} {x : Window n}
open JasmineQuota
open JasmineCollect
theorem actual (p : Rows D c q g A) (h : 0<r) (u : r*(j+l)≤D)
    (t : ∀ B∈A, singles B≤l*r^2) (H : Nat) :
    2^j*c*K g A H≤q*(2^j*c)*H*V g A H+H*budget A := by
  rw [(represented g A H).1,(represented g A H).2]
  exact collect p h u t (fun _ a => a) H

end Ternary.JasmineTotal
