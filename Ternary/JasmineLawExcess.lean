import Ternary.JasmineLowerMixed

/-! A directed test for an additive imbalance. -/
namespace Ternary.JasmineLaw
open Cycle Lift
set_option maxHeartbeats 19180000
set_option maxRecDepth 19186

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
def selected (v : Bool) (a : Nat) (B C : Box n) :=
  decide (span (!v) B C+a≤span v B C)

theorem absent (v : Bool) {a : Nat} (m : 0<a) (B : Box n) :
    selected v a B B=false := by
  simp [selected,GentianBalance.reflexive]
  omega

end Ternary.JasmineLaw
