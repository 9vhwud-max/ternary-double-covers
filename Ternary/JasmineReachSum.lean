import Ternary.JasmineReachSplit

/-! A joint incidence bound at two different thresholds. -/
namespace Ternary.JasmineReach
open Cycle Lift
set_option maxHeartbeats 19160000
set_option maxRecDepth 19166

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
theorem paired (e : Separate g g') (A : List (Box n)) (H : Nat) :
    V g A H+V g' A H≤tailMass A H+tailMass A (2*H+1) := by
  unfold V sample tailMass
  rw [←census_add,←census_add]
  exact census_mono 1 1 fun x => split e H (units A x)

end Ternary.JasmineReach
