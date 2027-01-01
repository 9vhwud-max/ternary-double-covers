import Ternary.HemlockVisualDual

/-! Exact identity for the bright tests. -/
namespace Ternary.HemlockVisual
open Cycle Lift
set_option maxHeartbeats 13320000
set_option maxRecDepth 13326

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
theorem measure (D : Gates n) (h : Double L) (s : ∀ w∈lit L, w∈A) (p : A.Nodup) :
    2*size (restrict (Closed D) A)+2*A.length+2^n = 4^n+2*size (Dual D A) := by
  rw [exact D h s]
  unfold Dual
  have a := HemlockBeam.count (U:=Outputs (diff D)) (HemlockSpan.linear (HemlockBridge.additive D)) p
  have b := HemlockBridge.image D
  omega

theorem bright (D : Gates n) (h : Double L) :
    2*size (restrict (Closed D) (lit L))+2^n*L.length+2^n =
      4^n+extra L+2*size (Dual D (lit L)) := by
  have a := measure (A:=lit L) D h (fun _ t => t) (HemlockTheta.clean _)
  have b := HemlockTheta.account (TernShift.even h)
  omega

end Ternary.HemlockVisual
