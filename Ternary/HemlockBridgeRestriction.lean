import Ternary.HemlockSpanJoint

/-! Comparing restricted dimensions. -/
namespace Ternary.HemlockBridge
open Cycle Lift
set_option maxHeartbeats 13310000
set_option maxRecDepth 13316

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
theorem compare (p : Additive J) (A : List (Win n)) :
    size (Blanked J A)+size (Outputs J)=4^n+size (restrict (Outputs J) A) := by
  induction A with
  | nil =>
    have e : Blanked J [] = arena := by
      funext F
      exact propext ⟨fun _ => True.intro,fun _ _ t => by cases t⟩
    rw [e,HemlockDegree.ambient,HemlockBeam.empty]
  | cons w A ih =>
    by_cases a : Live (Outputs J) A w
    · have h := HemlockClock.cost (HemlockSpan.linear p) a
      have k := HemlockSpan.live a p
      omega
    rw [HemlockSpan.inactive a,HemlockClock.silent a]
    exact ih

end Ternary.HemlockBridge
