import Ternary.JasmineRaiseWeight

/-! Loopless rows are paid by this mass. -/
namespace Ternary.JasmineRaise
open Cycle Lift
set_option maxHeartbeats 19130000
set_option maxRecDepth 19136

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
theorem dominance (p : ∀ B, g B B=false) (A : List (Box n)) (H : Nat) :
    V g A H≤tailMass A H :=
  census_mono 1 1 (fun x => count g p H (units A x))

end Ternary.JasmineRaise
