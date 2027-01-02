import Ternary.PeonyFeedComplete

/-! A single residual position inherits all divisibilities. -/
namespace Ternary.PeonyFeed
open Cycle Lift
set_option maxHeartbeats 22150000
set_option maxRecDepth 22156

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
theorem single (h : Base X p R B Q) (a : q∈Q) :
    Integral X (q::(R++B)) := by
  have s : (R++B++[q]).Sublist (p::(R++B++Q)) :=
    ((List.singleton_sublist.mpr a).append_left _).cons _
  exact is_integral (show (R++B++[q]).Perm (q::(R++B)) from by
    simpa only [List.append_nil] using (List.perm_middle (l₁:=R++B) (a:=q) (l₂:=[])))
    (sub h.safe.exacts s)

end Ternary.PeonyFeed
