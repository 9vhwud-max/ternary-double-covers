import Ternary.HyacinthIntegralFinal

/-! Sharp profiles built from exact multiplicities. -/
namespace Ternary.HyacinthAverage
open Cycle Lift
set_option maxHeartbeats 18330000
set_option maxRecDepth 18336

open Lower Chart
variable {q m d H Y Z : Nat}
open HyacinthScale
open HyacinthAtom
open HyacinthShell
open HyacinthIdentity
variable {T : (Nat → Nat) → Nat}
open HyacinthProfile
open HyacinthIntegral
def rising (q : Nat) (k : Nat) (f : Nat → Nat) :=
  if k=0 then 0 else q/k*f k

def stack (q : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k+1, f => stack q k f+rising q (k+1) f

theorem stacking (q m : Nat) : Additive (stack q m) := by
  intro c k f g
  induction m with
  | zero => simp [stack]
  | succ m ih =>
    simp only [stack,ih,rising,show m+1≠0 by omega,ite_false]
    grind

end Ternary.HyacinthAverage
