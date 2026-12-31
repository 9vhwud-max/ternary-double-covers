import Ternary.ReefTestScale

/-! The target holds in every dimension above the corresponding geometric scale. -/
namespace Ternary.ReefMatrix
open Cycle Lift
set_option maxHeartbeats 9950000
set_option maxRecDepth 9956

open GroveBulk (Portal)
open Wrenlet (Built)
open ReefNumber (Yield)
open ReefPieces (price)
variable {k F A N h i j t d b r G L n m e c U T W C p q : Nat}
open ReefWindow (Window)
open ReefNotice (Target)
open ReefTest (base capital)
theorem ladder (B : Portal k F A) (p : 2≤A) (q : k=2*A) (u : F≤k)
    (h n : Nat) (l : capital B*(base k F)^h≤n) : Target (A^h) n := by
  induction h generalizing n with
  | zero => exact ReefNotice.first n
  | succ h ih =>
    obtain ⟨d,j,w⟩ := ReefPieces.feasible B p q u (h+1)
    have m := Nat.le_trans (Nat.le_add_right _ _) j
    have t := Nat.le_trans (ReefTest.amount B (by omega) m) l
    let b := 4*A*price B (h+1)*d
    have e : capital B*(base k F)^h≤n-b := by unfold b; omega
    have v := ReefNotice.improve w (ReefPieces.positive B _) (ih (n-b) e)
    have z : n-b+b=n := by unfold b; omega
    exact z ▸ v

end Ternary.ReefMatrix
