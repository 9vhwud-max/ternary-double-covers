import Ternary.PeonyChooseTake

/-! A basis maximal under adding one outside position. -/
namespace Ternary.PeonyRest
open Cycle Lift
set_option maxHeartbeats 22140000
set_option maxRecDepth 22146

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
def Maximal (X : List α) (p : α → Bool) (R B Q : List (α → Bool)) :=
  Base X p R B Q ∧ ∀ q∈Q, ¬Fair X (q::(R++B))

theorem halt (h : Base X p R B Q) (t : ¬Maximal X p R B Q) :
    ∃ q L, Q.Perm (q::L) ∧ L.length+1=Q.length ∧ Base X p R (q::B) L := by
  apply Classical.byContradiction
  intro a
  apply t
  refine ⟨h,?_⟩
  intro q v w
  obtain ⟨L,s,f⟩ := pick v
  exact a ⟨q,L,s,f,PeonyChoose.take h s w⟩

end Ternary.PeonyRest
