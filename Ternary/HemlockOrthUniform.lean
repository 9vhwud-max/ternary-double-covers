import Ternary.HemlockAbsorbSplit

/-! The unweighted sum of all four-entry line sums. -/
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
def every : Gate := ⟨true,true,true,true,true⟩

def uniform : (n : Nat) → Gates n
  | 0 => ()
  | n+1 => (every,uniform n)

theorem all (a : Letter) : send every a=true := by
  cases a with
  | none => rfl
  | some a => simp [send,every]

theorem get (P : Band (n+1)) : parts every P =
    fun w => row P (some 0) w ^^ row P (some 1) w ^^ row P (some 2) w ^^ row P none w := by
  funext w
  simp [parts,collect,pay,every]

theorem rowStep (P : Band (n+1)) (a : Letter) :
    row (diff (uniform (n+1)) P) a =
      fun w => parts every P w ^^ diff (uniform n) (row P a) w := by
  funext w
  change ((send every a && parts every P w) ^^ diff (uniform n) (row P a) w)=_
  rw [all,Bool.true_and]

end Ternary.HemlockOrth
