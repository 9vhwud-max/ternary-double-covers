import Ternary.PeonyOriginBegin

/-! Remove an arbitrary member from the remaining comparisons. -/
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
theorem pick (a : q∈Q) : ∃ L, Q.Perm (q::L) ∧ L.length+1=Q.length := by
  obtain ⟨L,e⟩ := (List.singleton_sublist.mpr a).exists_perm_append
  exact ⟨_,e,e.length_eq.symm⟩

theorem move (a : Q.Perm (q::L)) :
    (p::((R++B)++Q)).Perm (p::((R++(q::B))++L)) := by
  apply List.Perm.cons
  rw [List.append_assoc,List.append_assoc,List.cons_append]
  exact List.Perm.append_left _ ((a.append_left _).trans List.perm_middle)

end Ternary.PeonyChoose
