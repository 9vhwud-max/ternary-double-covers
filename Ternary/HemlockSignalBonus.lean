import Ternary.HemlockSignalStar

/-! Every independent starred reading adds to the required dark dimension. -/
namespace Ternary.HemlockSignal
open Cycle Lift
set_option maxHeartbeats 13390000
set_option maxRecDepth 13396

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
theorem supplement (h : Double L) (f : Free (Bright L) A) (s : Starred A) :
    2^n+A.length≤day (uniform n) L := by
  have a := HemlockCount.upper (U:=Bright L) (HemlockFare.linear L)
    (extend h f s (TraceEdge.free n))
  rw [List.length_append,List.length_map,TraceShell.size] at a
  rw [day,HemlockSigned.dual]
  exact a

theorem force (h : Double L) (m : L.length<2^n)
    (f : Free (Bright L) A) (s : Starred A) :
    2*(2^n+A.length)+extra L≤2*night (uniform n) L := by
  have a := (HemlockRegion.deficit (uniform n) h).mp m
  have v := supplement h f s
  omega

end Ternary.HemlockSignal
