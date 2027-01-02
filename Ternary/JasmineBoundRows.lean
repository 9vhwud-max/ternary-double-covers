import Ternary.JasmineBoundLimit

/-! An additive test gives a proportional bound on the reverse fee. -/
namespace Ternary.JasmineBound
open Cycle Lift
set_option maxHeartbeats 19190000
set_option maxRecDepth 19196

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
theorem rows (a : n+(D+c)≤2*(q*c)) (v : Bool) (A : List (Box n)) :
    Rows D c q (selected v (D+c)) A := by
  intro B _; refine ⟨v,?_⟩
  intro C _ p
  have e := limit v B C
  have z := GentianVariance.all_sides B
  have t : span (!v) B C+(D+c)≤span v B C := of_decide_eq_true p
  exact ⟨t,by omega⟩

end Ternary.JasmineBound
