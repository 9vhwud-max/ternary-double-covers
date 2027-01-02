import Ternary.PeonyDecodeLength

/-! Count every positive answer on a row. -/
namespace Ternary.PeonyData
open Cycle Lift
set_option maxHeartbeats 22200000
set_option maxRecDepth 22206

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
def yes (P : List (α → Bool)) (x : α) := P.filter (fun p => p x)

theorem passed (r : q∈yes P x) : q x=true := (List.mem_filter.mp r).2

theorem below (P : List (α → Bool)) (x : α) : (yes P x).Sublist P :=
  List.filter_sublist

end Ternary.PeonyData
