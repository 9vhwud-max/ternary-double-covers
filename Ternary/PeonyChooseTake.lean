import Ternary.PeonyChoosePick

/-! Enlarge the independent list without changing its initial section. -/
namespace Ternary.PeonyChoose
open Cycle Lift
set_option maxHeartbeats 22130000
set_option maxRecDepth 22136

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
theorem take (h : Base X p R B Q) (a : Q.Perm (q::L))
    (b : Fair X (q::(R++B))) :
    Base X p R (q::B) L :=
  ⟨permute (move a) h.safe,is_fair List.perm_middle.symm b,h.pivot⟩

end Ternary.PeonyChoose
