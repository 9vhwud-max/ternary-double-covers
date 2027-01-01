import Ternary.HemlockClockTest

/-! Representing a redundant reading. -/
namespace Ternary.HemlockClock
open Cycle Lift
set_option maxHeartbeats 13270000
set_option maxRecDepth 13276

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
theorem silent (a : ¬Live U A w) :
    restrict U (w::A)=restrict U A := by
  rw [step]
  funext F
  apply propext
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  change F w=false
  cases t : F w with
  | false => rfl
  | true => exact False.elim (a ⟨F,h,t⟩)

theorem spans (u : Linear U) (a : ¬Live U A w) :
    ∃ H, Inside A H ∧ ∀ G, U G → scalar H G=G w := by
  apply HemlockLeaf.span u (coord w)
  intro G g t
  cases h : G w with
  | false => rfl
  | true => exact False.elim (a ⟨G,⟨g,t⟩,h⟩)

end Ternary.HemlockClock
