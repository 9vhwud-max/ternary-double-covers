import Ternary.HemlockSignalBonus

/-! Binary encoding of singleton positions and stars. -/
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
def single : Side → Nat
  | .one _ => 1
  | .omitOne _ => 0

def profile : {n : Nat} → Box n → Nat
  | 0, _ => 0
  | _+1, b => single b.1+2*profile b.2

def flag : Letter → Nat
  | none => 1
  | some _ => 0

def mask : {n : Nat} → Win n → Nat
  | 0, _ => 0
  | _+1, w => flag w.1+2*mask w.2

theorem bound (b : Box n) : profile b<2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    obtain ⟨s,b⟩ := b
    have u := ih b
    have a : single s≤1 := by cases s <;> simp [single]
    change single s+2*profile b<2^(n+1)
    rw [Nat.pow_succ]; omega

end Ternary.HemlockWidth
