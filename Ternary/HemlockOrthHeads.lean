import Ternary.HemlockOrthUniform

/-! The head and tail contributions to the bilinear form. -/
namespace Ternary.HemlockOrth
open Cycle Lift
set_option maxHeartbeats 13350000
set_option maxRecDepth 13356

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
def tails (D : Gates n) (P Q : Band (n+1)) :=
  scalar (diff D (row P (some 0))) (row Q (some 0)) ^^
  scalar (diff D (row P (some 1))) (row Q (some 1)) ^^
  scalar (diff D (row P (some 2))) (row Q (some 2)) ^^
  scalar (diff D (row P none)) (row Q none)

theorem split (P Q : Band (n+1)) :
    scalar (diff (uniform (n+1)) P) Q =
      (scalar (parts every P) (parts every Q) ^^ tails (uniform n) P Q) := by
  rw [HemlockAbsorb.split]
  simp only [rowStep,HemlockFlow.add,tails]
  rw [get Q]
  simp only [HemlockAbsorb.rightAdd]
  exact (show ∀ a b c d e f g h : Bool,
    ((a ^^ e) ^^ (b ^^ f) ^^ (c ^^ g) ^^ (d ^^ h))=
      ((a ^^ b ^^ c ^^ d) ^^ (e ^^ f ^^ g ^^ h)) by decide) _ _ _ _ _ _ _ _

end Ternary.HemlockOrth
