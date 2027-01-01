import Ternary.HemlockProjectPoint

/-! Dark cycles lift below the first two layers. -/
namespace Ternary.HemlockProject
open Cycle Lift
set_option maxHeartbeats 13170000
set_option maxRecDepth 13176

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
def lit (L : List (Box n)) : List (Win n) :=
  (windows n).filter (fun w => count L w != 0)

theorem member : w∈lit L ↔ ¬Dark L w := by
  simp [lit,IbisWindow.all,TernMeasure.dark]

theorem depth (h : Double L) (p : Null (lit L) F) : Deep 1 F := by
  intro z s
  apply p
  rw [member,TernMeasure.dark,trits h (show level z=0 by omega)]
  decide

theorem exact (h : Double L) (t : restrict (Closed D) (lit L) F) :
    ∃ G, diff D G=F ∧ Deep 2 G :=
  HemlockLifted.primitive (by decide : 0<1) t.1 (depth h t.2)

end Ternary.HemlockProject
