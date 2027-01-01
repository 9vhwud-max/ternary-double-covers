import Ternary.SkylitBudgetAnchor

/-! Marks inside a region cost at most the covered fractions of the occurrences. -/
namespace Ternary.SkylitSide
open Cycle Lift
set_option maxHeartbeats 11760000
set_option maxRecDepth 11766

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
open SkylitCore (core)
open SkylitSum (enclosed through)
open SkylitRegion (mass)
open SkylitDark (Safe Demand debt)
open SkylitInside (total)
open SkylitPoint (volume)
open SkylitMass (share unit fee pick)
open SkylitSlots (marks)
def budget (L : List (Box n)) (X : Set n) := (L.map fun g => share g X).sum

def outlay (L : List (Box n)) (X : Set n) :=
  total fun w => bit (enclosed X w)*TernMeasure.count L w

theorem first (g : Box n) (L : List (Box n)) (X : Set n) :
    outlay (g::L) X=marks X (sig g)+outlay L X := by
  unfold outlay marks
  simp only [TernMeasure.count,Nat.mul_add,SkylitInside.add]

theorem inside (L : List (Box n)) (X : Set n) : outlay L X≤budget L X := by
  induction L with
  | nil =>
    simp only [outlay,TernMeasure.count,Nat.mul_zero,SkylitInside.zero]
    exact Nat.zero_le _
  | cons b L ih =>
    rw [first]
    exact Nat.add_le_add (SkylitBudget.localCost _ _) ih

end Ternary.SkylitSide
