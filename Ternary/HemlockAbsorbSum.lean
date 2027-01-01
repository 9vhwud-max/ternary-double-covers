import Ternary.HemlockRegionTie

/-! Pairing over concatenation and a prefixed slice. -/
namespace Ternary.HemlockAbsorb
open Cycle Lift
set_option maxHeartbeats 13340000
set_option maxRecDepth 13346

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
theorem append (A B : List (Win n)) (F G : Band n) :
    product (A++B) F G = (product A F G ^^ product B F G) := by
  induction A with
  | nil => simp [product]
  | cons w A ih =>
    rw [List.cons_append,product,ih,product]
    exact (Bool.xor_assoc _ _ _).symm

theorem branch (A : List (Win n)) (a : Letter) (P Q : Band (n+1)) :
    product (IbisWindow.front a A) P Q=product A (row P a) (row Q a) := by
  induction A with
  | nil => rfl
  | cons w A ih =>
    change ((row P a w && row Q a w) ^^ product (IbisWindow.front a A) P Q)=_
    rw [ih]
    rfl

end Ternary.HemlockAbsorb
