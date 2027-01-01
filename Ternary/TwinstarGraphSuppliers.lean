import Ternary.TwinstarPathExtend

/-! Recording every occurrence in order. -/
namespace Ternary.TwinstarGraph
open Cycle Lift
set_option maxHeartbeats 11990000
set_option maxRecDepth 11996

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point)
open IbisRegion (Set rank)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisLift (part)
open IbisSettle (Win read)
open IbisWindow (windows)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisTilt (Incl cap)
open IbisPrice (full)
open IbisPoint (price Selection Test)
open TernShift (Dark Paired Visible)
open TernPhase (bit)
variable {n r : Nat} {x : Pt n} {a b c : Fin 3}
variable {X Y Z : Set n} {P Q : Set (n+1)} {g : Box n}
variable {L M R : List (Box n)} {w : Win n}
open TraceList (Null Free Total)
open IbisSum (meets keep)
open IbisCases (Picks)
open IbisCarry (rest send)
open SkylitDark (Demand Safe)
open SkylitBound (Cross)
variable {A B C : List (Pt n)} {U : List (Pt (n+1))}
open IbisCases (site scope)
open IbisRegion (Within points)
variable {W : Set n} {y : Pt n} {d : Nat}
open TwinstarMissing (less off Critical)
open TwinstarRobust (localRank lost)
inductive Every : List (Box n) → List (Pt n) → Prop where
  | done : Every [] []
  | step {g : Box n} {L : List (Box n)} {A : List (Pt n)} {x : Pt n} :
      sig g x=true → Every L A → Every (g::L) (x::A)

theorem all (p : Picks L A) (e : A.length=L.length) : Every L A := by
  induction p with
  | empty => exact Every.done
  | pass p _ =>
    have a := IbisPoint.count p
    rw [List.length_cons] at e
    omega
  | choose u _ ih =>
    rw [List.length_cons,List.length_cons] at e
    exact Every.step u (ih (by omega))

theorem useAll (p : Every L A) : Picks L A ∧ A.length=L.length := by
  induction p with
  | done => exact ⟨Picks.empty,rfl⟩
  | step u _ ih => exact ⟨Picks.choose u ih.1,congrArg Nat.succ ih.2⟩

theorem paid (t : Incl Y X) (L : List (Box n)) :
    price (keep L X) Y=price L Y := by
  rw [IbisSum.exactPrice,TwinstarRobust.saved t,IbisSum.exactPrice]

end Ternary.TwinstarGraph
