import Ternary.JasmineRaiseDominance

/-! A theorem for any compatible directed graph. -/
namespace Ternary.JasmineLift
open Cycle Lift
set_option maxHeartbeats 19140000
set_option maxRecDepth 19146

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
theorem directed (p : Rows D c q g A) (z : ∀ B, g B B=false)
    (h : 0<r) (u : r*(j+l)≤D) (t : n≤l*r^2) (w : 1≤q) (a : 1≤H) :
    Law q (2^j*c) (n*(A.length*2^n)) H (volume (Event g A)) (tailMass A H) :=
  monotone (dimension p h u t w a) (windows _ _) (dominance z A H)

end Ternary.JasmineLift
