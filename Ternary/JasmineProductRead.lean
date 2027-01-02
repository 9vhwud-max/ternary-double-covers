import Ternary.JasmineProductCompare

/-! Turn the power inequality into a linear constraint at a perfect power. -/
namespace Ternary.JasmineProduct
open Cycle Lift
set_option maxHeartbeats 19100000
set_option maxRecDepth 19106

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
open JasmineGrowth
theorem read {U P Y S k : Nat} (e : Law q Y S H U P) (w : 1≤q) (b : k^q≤H) :
    k*yieldAt q Y S U≤q*H*yieldAt q Y S P := by
  have f := Nat.le_trans (Nat.mul_le_mul_right ((yieldAt q Y S U)^q) b) e
  rw [←Nat.mul_pow] at f
  exact Nat.le_of_not_gt (fun z => Nat.not_le_of_lt
    (Nat.pow_lt_pow_left z (show q≠0 by omega)) f)

end Ternary.JasmineProduct
