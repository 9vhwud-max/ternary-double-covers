import Ternary.JasmineTotalActual

/-! A common cap increment with an arbitrary overestimate. -/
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
theorem regular (p : Rows D c q g A) (h : 0<r) (u : r*(j+l)≤D)
    (t : n≤l*r^2) (H : Nat) :
    2^j*c*K g A H≤q*(2^j*c)*H*V g A H+H*(n*(A.length*2^n)) := by
  have b : ∀ B∈A, singles B≤l*r^2 := by
    intro B _
    have := GentianVariance.all_sides B; omega
  exact Nat.le_trans (actual p h u b H)
    (Nat.add_le_add_left (Nat.mul_le_mul_left H (limit A)) _)

end Ternary.JasmineTotal
