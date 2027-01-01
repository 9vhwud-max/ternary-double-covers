import Ternary.HemlockProjectMarks

/-! Heavy marks and retained observations. -/
namespace Ternary.HemlockTheta
open Cycle Lift
set_option maxHeartbeats 13180000
set_option maxRecDepth 13186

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
open TernMeasure (count)
open HemlockFixed (restrict)
open TraceLine (Pt)
open IbisSettle (read)
open IbisBound (sig)
open HemlockProject (lit)
def extra (L : List (Box n)) := total (fun w => count L w - 2)

theorem clean (L : List (Box n)) : (lit L).Nodup :=
  (HemlockStart.once n).sublist (List.filter_sublist)

theorem fee (p : Paired L) (A : List (Win n)) :
    2*(A.filter (fun w => count L w != 0)).length +
      (A.map fun w => count L w - 2).sum = (A.map (count L)).sum := by
  induction A with
  | nil => rfl
  | cons w A ih =>
    rw [List.filter_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    have v := TernMeasure.even p w
    by_cases e : count L w=0
    · simp [e]
      omega
    have s : (count L w != 0)=true := by simp [e]
    rw [ite_eq_left s,List.length_cons]
    omega

end Ternary.HemlockTheta
