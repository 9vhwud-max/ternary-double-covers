import Ternary.JasmineBudgetIncident

/-! Every site with a witness pays once. -/
namespace Ternary.JasmineBudget
open Cycle Lift
set_option maxHeartbeats 19110000
set_option maxRecDepth 19116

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
theorem windows (g : Box n → Box n → Bool) (A : List (Box n)) :
    volume (Event g A)≤K g A 1 :=
  census_mono 1 1 (incident g A)

end Ternary.JasmineBudget
