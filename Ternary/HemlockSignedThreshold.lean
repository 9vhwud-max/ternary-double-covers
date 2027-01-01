import Ternary.HemlockSignedAdjoint

/-! Comparing ordinary bright and dark cycles suffices. -/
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
def Bright (L : List (Box n)) (F : Band n) :=
  Inside (lit L) F ∧ Closed (uniform n) F

theorem dual (L : List (Box n)) : Dual (uniform n) (lit L)=Bright L := by
  funext F
  apply propext
  rw [HemlockVisual.pair]
  constructor
  · rintro ⟨p,q⟩
    refine ⟨p,?_⟩
    intro w
    have t := q (HemlockFlow.unit w)
    rw [dot,HemlockFlow.swap,HemlockFlow.point] at t
    exact t
  rintro ⟨p,t⟩
  refine ⟨p,fun G => ?_⟩
  rw [dot,HemlockPeak.equal.mp t,HemlockFlow.blank]

theorem threshold (h : Double L) :
    2^n≤L.length ↔ 2*night (uniform n) L<extra L+2*size (Bright L) := by
  rw [HemlockRegion.criterion (uniform n) h,day,dual]

end Ternary.HemlockSigned
