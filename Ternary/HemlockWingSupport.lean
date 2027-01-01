import Ternary.HemlockWingCode

/-! Restriction and disjoint products. -/
namespace Ternary.HemlockWing
open Cycle Lift
set_option maxHeartbeats 13250000
set_option maxRecDepth 13256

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
theorem shift (s : Inside A F) (w : Win n) : Inside (w::A) F :=
  fun _ h => List.mem_cons_of_mem _ (s _ h)

theorem single (A : List (Win n)) (w : Win n) :
    Inside (w::A) (HemlockFlow.unit w) :=
  fun _ h => List.mem_cons.mpr (Or.inl (HemlockFlow.signal.mp h))

theorem away (s : Inside A F) (t : w∉A) : F w=false := by
  cases h : F w with
  | false => rfl
  | true => exact False.elim (t (s _ h))

theorem vanish (s : Inside A F) (t : Null A G) : scalar F G=false := by
  unfold scalar
  induction windows n with
  | nil => rfl
  | cons w B ih =>
    rw [HemlockFlow.product,ih]
    cases e : F w with
    | false => rfl
    | true => rw [t w (s w e)]; rfl

end Ternary.HemlockWing
