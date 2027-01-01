import Ternary.HemlockSplitForm

/-! Separating window functions by four channels. -/
namespace Ternary.HemlockSplit
open Cycle Lift
set_option maxHeartbeats 13080000
set_option maxRecDepth 13086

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
theorem separate (g : Gate) (p : row P (some 0)=row Q (some 0))
    (l : left g P=left g Q) (r : right g P=right g Q) (b : parts g P=parts g Q) :
    P=Q := by
  have cut : ∀ u a b : Bool, (u ^^ a)=(u ^^ b) → a=b := by decide
  have s (i : Fin 3) (w : Win n) : P (some i,w)=Q (some i,w) := by
    rcases (show ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 by decide) i with rfl|rfl|rfl
    · exact congrFun p w
    · unfold left at l
      rw [p] at l
      exact cut _ _ _ (congrFun l w)
    unfold right at r
    rw [p] at r
    exact cut _ _ _ (congrFun r w)
  funext ⟨i,w⟩
  cases i with
  | some i => exact s i w
  | none =>
    have h := congrFun b w
    simp only [parts,collect,row,s] at h
    exact cut _ _ _ h

end Ternary.HemlockSplit
