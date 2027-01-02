import Ternary.PeonyDataContains

/-! Every cell has its normalized size. -/
namespace Ternary.PeonyRecovery
open Cycle Lift
set_option maxHeartbeats 22210000
set_option maxRecDepth 22216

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
theorem measure (h : Model X p R B D) (x : α) :
    2^(R++B).length*(cell X (R++B) x).length=X.length :=
  mass h.1.fair _

end Ternary.PeonyRecovery
