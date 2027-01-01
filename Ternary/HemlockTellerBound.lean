import Ternary.HemlockTellerCount

/-! The physical rank and profile count add. -/
namespace Ternary.HemlockTeller
open Cycle Lift
set_option maxHeartbeats 13440000
set_option maxRecDepth 13446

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
open HemlockSigned (Bright)
open TraceLine (Even)
open TraceShell (grid grow)
variable {X Y : IbisRegion.Set n} {b : Box n} {R : List (Pt n)}
open HemlockFare (fixed)
open HemlockWidth (single profile flag mask top)
variable {j : Nat} {s : Side}
open HemlockSignal (Starred)
open HemlockDawn (Layer)
theorem bound (h : Double L) (j : Nat) :
    2^n+census L j≤size (Layer L j) := by
  induction j with
  | zero => exact HemlockDense.start h
  | succ j ih =>
    have a := increment L j
    rw [census]
    omega

theorem support (h : Double L) (j : Nat) :
    2^n+census L j ≤ day (uniform n) L := by
  rw [day,HemlockSigned.dual]
  exact Nat.le_trans (bound h j)
    (HemlockCount.compare (V:=Bright L) (U:=Layer L j) (HemlockFare.linear L)
      (fun _ p => p.1))

end Ternary.HemlockTeller
