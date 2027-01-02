import Ternary.JasmineGrowthDimension

/-! Monotone replacement of the two counts. -/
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
theorem monotone {U P U' P' Y S : Nat} (e : Law q Y S H U P)
    (a : U'≤U) (b : P≤P') : Law q Y S H U' P' := by
  have f : yieldAt q Y S U'≤yieldAt q Y S U :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ a) _
  have z : yieldAt q Y S P≤yieldAt q Y S P' :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ b) _
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f q))
    (Nat.le_trans e (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ z) q))

end Ternary.JasmineProduct
