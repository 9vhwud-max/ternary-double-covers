import Ternary.HemlockOrthHeads

/-! Symmetry of the line-sum differential. -/
namespace Ternary.HemlockSigned
open Cycle Lift
set_option maxHeartbeats 13360000
set_option maxRecDepth 13366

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
open HemlockTheta (extra Hidden)
open HemlockLoose (Lifted)
variable {U V : Band n → Prop} {J : Band n → Band n} {φ : Band n → Bool}
open HemlockCount (size)
open HemlockDegree (arena Act Active stop)
open HemlockLight (drop)
variable {z : Win n}
open HemlockFlow (scalar)
open HemlockWing (Inside Relations)
open HemlockClock (Live)
open HemlockSpan (Outputs Additive Blanked)
open HemlockVisual (Dual)
open HemlockRegion (night day)
open HemlockFlow (product)
open TernShift (Visible)
open HemlockOrth (every uniform)
theorem adjoint (F G : Band n) :
    scalar (diff (uniform n) F) G=scalar (diff (uniform n) G) F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [HemlockOrth.split,HemlockOrth.split,HemlockFlow.swap (parts every F)]
    unfold HemlockOrth.tails
    rw [ih (row F (some 0)),ih (row F (some 1)),ih (row F (some 2)),ih (row F none)]

theorem dot (F G : Band n) :
    scalar F (diff (uniform n) G)=scalar (diff (uniform n) F) G := by
  rw [HemlockFlow.swap,adjoint]

end Ternary.HemlockSigned
