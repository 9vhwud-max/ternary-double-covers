import Ternary.JasmineJointFailure

/-! Convert one failed comparison to one of the graph events. -/
namespace Ternary.JasmineJoint
open Cycle Lift
set_option maxHeartbeats 19200000
set_option maxRecDepth 19206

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
theorem union (a : Nat) (A : List (Box n)) :
    volume (fun x => ¬Uniform a A x)≤K (selected true a) A 1+K (selected false a) A 1 :=
  Nat.le_trans (GentianVolume.vol_add (fun _ => failure)) (Nat.add_le_add
    (windows _ _) (windows _ _))

end Ternary.JasmineJoint
