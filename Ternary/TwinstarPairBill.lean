import Ternary.TwinstarPairKept

/-! An exact comparison of the two contact counts. -/
namespace Ternary.TwinstarPair
open Cycle Lift
set_option maxHeartbeats 11860000
set_option maxRecDepth 11866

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
open TwinstarLayer (cylinder drop)
open TwinstarRaise (raiseBox raise)
def TwinTest (X : Set n) (L : List (Box n)) :=
  ∀ Z, Incl Z X → 2*dim Z≤price L Z

theorem liftTest (h : TwinTest X L) : Test (cylinder X) (raise L) := by
  intro P v
  rw [same]
  exact Nat.le_trans (TwinstarLayer.dimBound _) (h _ (TwinstarLayer.dropSub v))

theorem gather (h : TwinTest X L) :
    ∃ U, Picks (raise L) U ∧ Total (Supported (cylinder X)) U := by
  obtain ⟨U,p,_,t,_⟩ := IbisPoint.basis.mp (liftTest h)
  exact ⟨U,p,t⟩

end Ternary.TwinstarPair
