import Ternary.HemlockFlowPair

/-! Evaluating with a single supported test. -/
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
theorem blank (F : Band n) : scalar (vac n) F=false := by
  unfold scalar
  induction windows n with
  | nil => rfl
  | cons x A ih => rw [product,ih];rfl

open Classical in
noncomputable def unit (w : Win n) : Band n := fun x => decide (x=w)

theorem signal : unit z w=true ↔ w=z := by
  classical
  simp [unit]

theorem off (t : w≠z) : unit z w=false := by
  cases h : unit z w with
  | false => rfl
  | true => exact False.elim (t (signal.mp h))

theorem point (w : Win n) (F : Band n) : scalar (unit w) F=F w := by
  classical
  have h : ∀ A : List (Win n), A.Nodup →
      product A (unit w) F=(if w∈A then F w else false) := by
    intro A p
    induction A with
    | nil => simp [product]
    | cons x A ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp p
      rw [product,ih b]
      by_cases e : w=x
      · subst x; simp [unit,a]
      simp [off (Ne.symm e),e]
  rw [scalar,h _ (HemlockStart.once n),ite_eq_left (IbisWindow.all w)]

end Ternary.HemlockFlow
