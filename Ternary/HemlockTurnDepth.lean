import Ternary.HemlockPeakClosed

/-! Star filtration of a window word. -/
namespace Ternary.HemlockTurn
open Cycle Lift
set_option maxHeartbeats 13110000
set_option maxRecDepth 13116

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
def level : {n : Nat} → Win n → Nat
  | 0, _ => 0
  | _+1, (some _,w) => level w
  | _+1, (none,w) => level w + 1

def Deep (k : Nat) (F : Band n) := ∀ w, level w < k → F w=false

theorem down (g : Gate) (h : Deep k P) :
    Deep k (row P (some 0)) ∧ Deep k (left g P) ∧ Deep k (right g P) := by
  have t (i : Fin 3) (w : Win n) (e : level w < k) :
      row P (some i) w=false := h (some i,w) e
  refine ⟨t 0,?_,?_⟩
  · intro w e
    rw [left,t 0 w e,t 1 w e]; simp
  intro w e
  rw [right,t 0 w e,t 2 w e]; simp

end Ternary.HemlockTurn
