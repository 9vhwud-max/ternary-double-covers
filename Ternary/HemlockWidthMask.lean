import Ternary.HemlockWidthProfile

/-! A canonical window at the top of each box. -/
namespace Ternary.HemlockWidth
open Cycle Lift
set_option maxHeartbeats 13400000
set_option maxRecDepth 13406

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
theorem empty (w : Win n) : mask w=0 ↔ level w=0 := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    have v := ih w
    cases a with
    | some a =>
      change 0+2*mask w=0 ↔ level w=0
      omega
    | none =>
      change 1+2*mask w=0 ↔ level w+1=0
      omega

def head : Side → Letter
  | .one _ => none
  | .omitOne i => some (if i=0 then 1 else 0)

def top : {n : Nat} → Box n → Win n
  | 0, _ => ()
  | _+1, b => (head b.1,top b.2)

theorem topMask (b : Box n) : mask (top b)=profile b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨s,b⟩ := b
    change flag (head s)+2*mask (top b)=single s+2*profile b
    rw [ih]
    cases s <;> rfl

end Ternary.HemlockWidth
