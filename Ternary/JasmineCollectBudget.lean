import Ternary.JasmineQuotaCollection

/-! Sum the singleton budgets of the actual anchors. -/
namespace Ternary.JasmineCollect
open Cycle Lift
set_option maxHeartbeats 19070000
set_option maxRecDepth 19076

open Lower Chart
open JasmineSignal JasmineScale JasminePrice
open GentianLedger (kept_eq)
open GentianVariance (singles)
open HyacinthVertex HyacinthSampling
variable {n r l j D c q H t : Nat} {B C : Box n} {A L : List (Box n)}
variable {g : Box n → Box n → Bool} {x : Window n}
open JasmineQuota
def budget (A : List (Box n)) :=
  total A (fun B => singles B*2^n)

theorem limit (A : List (Box n)) : budget A ≤ n*(A.length*2^n) := by
  unfold budget
  have a := GentianLedger.total_limit (t:=n*2^n) A (fun B => singles B*2^n)
    (fun B _ => Nat.mul_le_mul_right _ (show singles B≤n by
      have := GentianVariance.all_sides B; omega))
  exact Nat.le_trans a (Nat.le_of_eq (by ac_rfl))

end Ternary.JasmineCollect
