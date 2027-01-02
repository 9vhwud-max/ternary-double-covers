import Ternary.JasmineLawPartition

/-! The two charges use disjoint singleton axes. -/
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
theorem limit (v : Bool) (B C : Box n) :
    span v B C+span (!v) B C≤singles B := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [GentianHead.span_step,GentianHead.span_step,singles,
      Nat.add_add_add_comm]
    apply Nat.add_le_add _ (ih _ _)
    unfold GentianMeeting.firstLoss
    generalize B.1=s
    generalize C.1=e
    cases s <;> cases e <;> cases v <;> decide +revert

end Ternary.JasmineBound
