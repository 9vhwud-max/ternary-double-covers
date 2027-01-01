import Ternary.HemlockConnectRead

/-! Brightness of a read is exactly visibility. -/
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
theorem iffVisible : Bright L (read X) ↔ Visible L X := by
  constructor
  · intro t w d
    exact HemlockWing.away t.1 (fun e => HemlockProject.member.mp e d)
  intro h
  refine ⟨?_,closed X⟩
  intro w t
  apply HemlockProject.member.mpr
  intro d
  rw [h w d] at t
  contradiction

theorem actual (t : b∈L) : Bright L (read (sig b)) :=
  iffVisible.mpr (fun _ d => d _ t)

theorem field (h : Double L) (u : Even X) : Bright L (read X) :=
  iffVisible.mpr (TernTrace.anyField h u)

end Ternary.HemlockConnect
