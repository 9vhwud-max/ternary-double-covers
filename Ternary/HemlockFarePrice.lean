import Ternary.HemlockFareGrid

/-! Every independent list of visible observations survives. -/
namespace Ternary.HemlockFare
open Cycle Lift
set_option maxHeartbeats 13380000
set_option maxRecDepth 13386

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
theorem linear (L : List (Box n)) : Linear (Bright L) := by
  rw [←HemlockSigned.dual]
  exact HemlockWing.linear _ _

theorem lower {V : IbisRegion.Set n → Prop} (p : Free V R)
    (t : ∀ X, V X → Visible L X) : R.length≤day (uniform n) L := by
  have q := HemlockCount.upper (U:=Bright L) (linear L)
    (free p (fun X a => HemlockConnect.iffVisible.mpr (t X a)))
  rw [List.length_map] at q
  rw [day,HemlockSigned.dual]
  exact q

theorem floor (h : Double L) : 2^n≤day (uniform n) L := by
  rw [←TraceShell.size]
  exact lower (TraceEdge.free n) (fun _ t => TernTrace.anyField h t)

end Ternary.HemlockFare
