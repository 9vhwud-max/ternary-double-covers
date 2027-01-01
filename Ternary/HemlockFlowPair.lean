import Ternary.HemlockLightStrict

/-! Binary pairing on the window table. -/
namespace Ternary.HemlockFlow
open Cycle Lift
set_option maxHeartbeats 13240000
set_option maxRecDepth 13246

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
def product : List (Win n) → Band n → Band n → Bool
  | [],_,_ => false
  | x::A,F,G => (F x && G x) ^^ product A F G

def scalar (F G : Band n) := product (windows n) F G

theorem plus (A : List (Win n)) (F G H : Band n) :
    product A (fun z => F z ^^ G z) H=(product A F H ^^ product A G H) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    rw [product,ih,product,product]
    cases F x <;> cases G x <;> cases H x <;>
      cases product A F H <;> cases product A G H <;> rfl

theorem add (F G H : Band n) :
    scalar (fun z => F z ^^ G z) H=(scalar F H ^^ scalar G H) :=
  plus _ F G H

theorem swap (F G : Band n) : scalar F G=scalar G F := by
  unfold scalar
  induction windows n with
  | nil => rfl
  | cons x A ih => simp only [product,Bool.and_comm (F x),ih]

end Ternary.HemlockFlow
