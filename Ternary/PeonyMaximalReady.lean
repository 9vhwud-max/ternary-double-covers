import Ternary.PeonyMaximalLift

/-! An ordered description of all remaining coordinates. -/
namespace Ternary.PeonyMaximal
open Cycle Lift
set_option maxHeartbeats 22170000
set_option maxRecDepth 22176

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
def Model (X : List α) (p : α → Bool) (R B : List (α → Bool)) (D : List (Entry α)) :=
  Base X p R B (D.map Entry.out) ∧ Valid X R B D

theorem ready (h : Safe X P k) (b : Doubles X P) :
    ∃ p R B, ∃ D : List (Entry α),
      P.Perm (p::((R++B)++D.map Entry.out)) ∧ k≤R.length+1 ∧ Model X p R B D := by
  obtain ⟨p,R,B,Q,g,v,e⟩ := complete h b
  obtain ⟨D,r,l⟩ := lift_rules e (S:=Q) (fun _ a => a)
  subst Q
  exact ⟨_,_,_,_,g,v,e.1,l⟩

end Ternary.PeonyMaximal
