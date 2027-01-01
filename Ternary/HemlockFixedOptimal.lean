import Ternary.HemlockPressUnique

/-! Exact costs for cyclic information sets. -/
namespace Ternary.HemlockFixed
open Cycle Lift
set_option maxHeartbeats 13160000
set_option maxRecDepth 13166

open IbisSettle (Win)
open IbisWindow (windows front push)
open TraceList (Linear Null Free Total reduceAt)
open TernShift (Paired Dark)
open SkylitInside (total)
variable {n : Nat}
open HemlockGraph (Letter Band Gate Gates pay send collect)
variable {g : Gate} {D : Gates n} {F G H K : Band n}
variable {P Q : Band (n+1)} {w : Win n} {a : Letter} {L : List (Box n)}
open HemlockTrack (row parts diff Closed)
open HemlockSplit (form left right)
open HemlockPeak (vac)
variable {k : Nat}
open HemlockTurn (level Deep)
variable {A B C : List (Win n)}
open HemlockStart (pivots)
open HemlockColors (Matches)
theorem basis (D : Gates n) : Total (Closed D) (pivots n) := by
  intro F h s w
  have t : Closed D (vac n) := fun x => HemlockTrack.zero D x
  exact congrFun (HemlockPress.unique h t s) w

theorem sharp (D : Gates n) (p : Free (Closed D) A) (q : Total (Closed D) B) :
    2*A.length≤4^n+2^n ∧ 4^n+2^n≤2*B.length := by
  have a := TraceField.compare (HemlockTrack.linear D) p (basis D)
  have b := TraceField.compare (HemlockTrack.linear D) (HemlockPress.free D) q
  have c := HemlockColors.length n
  omega

end Ternary.HemlockFixed
