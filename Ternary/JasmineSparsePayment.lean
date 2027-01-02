import Ternary.JasmineDenseRead

/-! Pay both reserve terms from the power budget. -/
namespace Ternary.JasmineSparse
open Cycle Lift
set_option maxHeartbeats 19220000
set_option maxRecDepth 19226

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
open FuchsiaSelect (flag)
open FuchsiaLocal (part)
open GentianVolume (volume)
open HyacinthIncident (Event)
open HyacinthRow
open JasmineProduct
open JasmineBudget
open JasmineNext
open JasmineRaise
open JasmineLift
variable {g' : Box n → Box n → Bool}
open JasmineSurface
open JasmineReach
open JasmineLower
open GentianChannels (span)
variable {v : Bool}
open JasmineLaw
open JasmineBound
open FuchsiaSpread
open JasmineJoint
open JasmineDense
theorem payment (w : 2≤q) (z : 8*q*H≤2^j) (e : n+(D+c)≤2*(q*c)) :
    q*H*(2*n) ≤ (q-1)*(2^j*c) := by
  have f := Nat.mul_le_mul_left (q*H*2) (show n≤2*(q*c) by omega)
  have b := Nat.mul_le_mul_left (q*H*4*c) (show q≤2*(q-1) by omega)
  have d := Nat.mul_le_mul_right ((q-1)*c) z
  grind

end Ternary.JasmineSparse
