import Ternary.ReefWindowMove

/-! Repeatedly applying the same mixed cover. -/
namespace Ternary.ReefNotice
open Cycle Lift
set_option maxHeartbeats 9930000
set_option maxRecDepth 9936

open GroveBulk (Portal)
open Wrenlet (Built)
open ReefNumber (Yield)
open ReefPieces (price)
variable {k F A N h i j t d b r G L n m e c U T W C p q : Nat}
open ReefWindow (Window)
def Target (G n : Nat) :=
  ∃ e, Realized n (2^n+e) ∧ G*e≤4*2^n

theorem iterate (u : Yield G L d) (w : Window G L m 0 n) (j : Nat) :
    Window G L m j (n+j*d) := by
  induction j with
  | zero => simpa using w
  | succ j ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact ReefWindow.move u ih

theorem repeatRows (u : Yield G L d) (p : 0<L) (v : Realized n (2^n+e))
    (s : G*e≤4*A*2^n) : Target G (n+4*A*L*d) :=
  ReefWindow.finish p (iterate u ⟨e,v,ReefWindow.begin s⟩ (4*A*L))

end Ternary.ReefNotice
