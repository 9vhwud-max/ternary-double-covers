import Ternary.HemlockSignedThreshold

/-! All point-table reads are cycles. -/
namespace Ternary.HemlockConnect
open Cycle Lift
set_option maxHeartbeats 13370000
set_option maxRecDepth 13376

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
theorem mark (X : IbisRegion.Set (n+1)) : parts every (read X)=vac n := by
  rw [HemlockOrth.get]
  funext w
  change ((read (IbisLift.part X 0) w ^^ read (IbisLift.part X 1) w ^^
    read (IbisLift.part X 2) w) ^^ (read (IbisLift.part X 0) w ^^
    read (IbisLift.part X 1) w ^^ read (IbisLift.part X 2) w))=false
  simp

theorem closed (X : IbisRegion.Set n) : Closed (uniform n) (read X) := by
  induction n with
  | zero => intro _;rfl
  | succ n ih =>
    rintro ⟨a,w⟩
    change row (diff (uniform (n+1)) (read X)) a w=false
    rw [HemlockOrth.rowStep,mark]
    have r : Closed (uniform n) (row (read X) a) := by
      cases a with
      | some i => exact ih (IbisLift.part X i)
      | none =>
        have k : row (read X) none=read (IbisThree.trace X) :=
          funext (IbisSettle.star _)
        rw [k]
        exact ih _
    change (false ^^ diff (uniform n) (row (read X) a) w)=false
    rw [r w]; rfl

end Ternary.HemlockConnect
