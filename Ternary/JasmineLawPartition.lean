import Ternary.JasmineLawExcess

/-! The two tests use disjoint sets of partners. -/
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
theorem partition {a : Nat} (m : 0<a) :
    Separate (n:=n) (selected true a) (selected false a) := by
  refine ⟨absent true m,absent false m,?_⟩
  intro B C
  simp only [selected,Bool.not_true,Bool.not_false,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

end Ternary.JasmineLaw
