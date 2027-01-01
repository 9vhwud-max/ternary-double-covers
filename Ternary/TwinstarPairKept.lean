import Ternary.TwinstarRaiseContact

/-! The first two sections account for all lifted contacts. -/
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
theorem equal (L : List (Box n)) (P : Set (n+1)) :
    keep (raise L) P=raise (keep L (drop P)) := by
  unfold keep raise
  induction L with
  | nil => rfl
  | cons g L ih =>
    rw [List.map_cons,List.filter_cons,List.filter_cons,TwinstarRaise.touch,ih]
    cases meets (drop P) g <;> simp

theorem same (L : List (Box n)) (P : Set (n+1)) :
    price (raise L) P=price L (drop P) := by
  rw [IbisSum.exactPrice,IbisSum.exactPrice,equal,raise,List.length_map]

end Ternary.TwinstarPair
