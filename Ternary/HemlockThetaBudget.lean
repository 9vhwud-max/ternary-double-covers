import Ternary.HemlockThetaCost

/-! The exact price of the bright observation set. -/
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
theorem account (p : Paired L) :
    2*(lit L).length + extra L = 2^n*L.length :=
  (fee p (windows n)).trans (SkylitPrice.sum L)

def Hidden (D : Gates n) (L : List (Box n)) (B : List (Win n)) (F : Band n) :=
  Closed D F ∧ Null (lit L) F ∧ Null B F

theorem supported (t : Hidden D L B F) (e : F w=true) : Dark L w := by
  apply Classical.byContradiction
  intro s
  rw [t.2.1 _ (HemlockProject.member.mpr s)] at e
  contradiction

end Ternary.HemlockTheta
