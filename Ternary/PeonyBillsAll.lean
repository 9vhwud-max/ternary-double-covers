import Ternary.PeonySaleDistance

/-! Leg loads are bounded even outside the basis. -/
namespace Ternary.PeonyBills
open Cycle Lift
set_option maxHeartbeats 22330000
set_option maxRecDepth 22336

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
open PeonyRead
open PeonySafe
open PeonyGate
open PeonyRoot
open PeonyOrigin
open PeonyChoose
open PeonyRest
open PeonyFeed
open PeonyExtend
open PeonyMaximal NerineCells
variable {D E F : List (Entry α)} {d e f : Entry α}
open PeonySplit
open PeonyDecode
open PeonyData
open PeonyRecovery
open PeonyTop
open PeonyCap
open PeonyWings
open PeonyFlip
open PeonyTurn
open PeonyGatepost
open PeonyRight
open PeonyHeld
open PeonyCode
open PeonyLock
open PeonySale
theorem all_legs (h : Model X p R B D) (q : α → Bool) :
    (legs D q).length≤1 := by
  by_cases a : q∈B
  · exact one h a
  have w : legs D q=[] := by
    apply List.filter_eq_nil_iff.mpr
    exact fun d u v => a ((h.2 d u).2.1.subset (present.mp v))
  rw [w]
  exact Nat.zero_le _

end Ternary.PeonyBills
