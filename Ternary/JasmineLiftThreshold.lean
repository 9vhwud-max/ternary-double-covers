import Ternary.JasmineLiftDirected

/-! The linear consequence at a selected scale. -/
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
theorem threshold (p : Rows D c q g A) (z : ∀ B, g B B=false)
    (h : 0<r) (u : r*(j+l)≤D) (t : n≤l*r^2) (w : 1≤q) (a : 1≤H)
    {k : Nat} (b : k^q≤H) :
    k*yieldAt q (2^j*c) (n*(A.length*2^n)) (volume (Event g A))≤
      q*H*yieldAt q (2^j*c) (n*(A.length*2^n)) (tailMass A H) :=
  JasmineProduct.read (directed p z h u t w a) w b

end Ternary.JasmineLift
