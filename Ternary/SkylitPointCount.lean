import Ternary.SkylitDarkCharge

/-! Actual cardinalities on the ternary cube. -/
namespace Ternary.SkylitPoint
open Cycle Lift
set_option maxHeartbeats 11710000
set_option maxRecDepth 11716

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
def volume (X : Set n) := ((TraceShell.cube n).map fun x => bit (X x)).sum

theorem branches (P : Set (n+1)) :
    volume P=volume (part P 0)+volume (part P 1)+volume (part P 2) := by
  unfold volume
  rw [TraceShell.cube]
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,part]

theorem void (n : Nat) : volume (IbisPrice.nil n)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [branches]
    simp only [IbisSlice.partNil,ih]

end Ternary.SkylitPoint
