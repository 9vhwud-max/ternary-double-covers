import Ternary.HemlockWidthMask

/-! Coordinate decisions for marks. -/
namespace Ternary.HemlockNight
open Cycle Lift
set_option maxHeartbeats 13410000
set_option maxRecDepth 13416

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
def reads (s : Side) (x : Letter) : Bool :=
  match x with
  | none => decide (single s=1)
  | some i => decide (s.hit i=1)

theorem fixed (s : Side) (b : Box n) (i : Fin 3) (w : Win n) :
    read (sig (n:=n+1) (s,b)) (some i,w)=
      (reads s (some i) && read (sig b) w) := by
  rw [IbisSettle.fixed,IbisBound.split]
  by_cases e : s.hit i=1
  · simp [reads,e]
  simp [reads,e,TernMeasure.blank]

theorem table : ∀ a : Fin 3, ∀ t : Bool,
    let h := fun s => (reads s (some 0) && t) ^^
      (reads s (some 1) && t) ^^ (reads s (some 2) && t)
    h (.one a)=t ∧ h (.omitOne a)=false := by decide

end Ternary.HemlockNight
