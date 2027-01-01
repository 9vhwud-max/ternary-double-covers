import Ternary.TwinstarGraphSuppliers

/-! A full independent assignment with any prescribed root. -/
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
def Rooted (X : Set n) (L : List (Box n)) (x : Pt n) :=
  ∃ A, Every (keep L X) A ∧ Free (Supported X) (x::A) ∧ Total (Supported X) (x::A)

theorem choose (h : Critical X L) (a : X x=true) :
    ∃ A, Every (keep L X) A ∧ Selection (off X (site x)) (keep L X) A := by
  have t : Test (off X (site x)) (keep L X) := by
    intro Y u
    rw [paid (IbisTilt.trans u (TwinstarMissing.left _ _))]
    exact TwinstarRobust.allowed h (TwinstarMissing.remove a) Y u
  obtain ⟨A,p⟩ := IbisPoint.basis.mp t
  refine ⟨A,all p.1 ?_,p⟩
  rw [p.2.2.2,(TwinstarEdge.pin h a).2.1,IbisSum.exactPrice]

theorem rooted (h : Critical X L) (a : X x=true) : Rooted X L x := by
  obtain ⟨A,q,p⟩ := choose h a
  refine ⟨A,q,TwinstarPath.extend p ?_⟩
  rw [(useAll q).2,←IbisSum.exactPrice]
  exact h.1

end Ternary.TwinstarGraph
