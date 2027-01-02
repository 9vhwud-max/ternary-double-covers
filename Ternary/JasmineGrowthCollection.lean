import Ternary.JasmineTotalRegular

/-! A sharp tail inequality with the actual row budgets. -/
namespace Ternary.JasmineGrowth
open Cycle Lift
set_option maxHeartbeats 19090000
set_option maxRecDepth 19096

open Lower Chart
open JasmineSignal JasmineScale JasminePrice
open GentianLedger (kept_eq)
open GentianVariance (singles)
open HyacinthVertex HyacinthSampling
variable {n r l j D c q H t : Nat} {B C : Box n} {A L : List (Box n)}
variable {g : Box n → Box n → Bool} {x : Window n}
open JasmineQuota
open JasmineCollect
open JasmineDrift JasmineTotal
def Law (q Y S H U P : Nat) :=
  H*(yieldAt q Y S U)^q ≤ (q*H*yieldAt q Y S P)^q

theorem collection (p : Rows D c q g A) (h : 0<r) (u : r*(j+l)≤D)
    (t : ∀ B∈A, singles B≤l*r^2) (w : 1≤q) (a : 1≤H) :
    Law q (2^j*c) (budget A) H (K g A 1) (V g A H) :=
  JasmineRelease.tail w a (actual p h u t) (rise _ _)

end Ternary.JasmineGrowth
