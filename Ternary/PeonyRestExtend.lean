import Ternary.PeonyRestHalt

/-! Reach such a basis by strict descent. -/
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
theorem extend (h : Base X p R B Q) (l : Q.length≤n) :
    ∃ G L, (p::((R++B)++Q)).Perm (p::((R++G)++L)) ∧ Maximal X p R G L := by
  induction n generalizing B Q with
  | zero =>
    refine ⟨B,Q,.refl _,h,?_⟩
    intro q u
    have s := List.length_pos_of_mem u
    omega
  | succ n ih =>
    by_cases a : Maximal X p R B Q
    · exact ⟨B,Q,.refl _,a⟩
    obtain ⟨q,L,g,v,t⟩ := halt h a
    obtain ⟨G,V,r,e⟩ := ih t (by omega)
    exact ⟨G,V,(move g).trans r,e⟩

end Ternary.PeonyRest
