import Ternary.PeonyRecoveryPay

/-! Count every accepting test including the distinguished position. -/
namespace Ternary.PeonyTop
open Cycle Lift
set_option maxHeartbeats 22220000
set_option maxRecDepth 22226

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
theorem capacity (h : Model X p R B D) (a : x∈X) :
    (yes (table p R B D) x).length≤(R++B).length+1 :=
  size_cap h.1.safe.pos (measure h x) (contains h a) (h.1.safe.cap _ (below _ _))

end Ternary.PeonyTop
