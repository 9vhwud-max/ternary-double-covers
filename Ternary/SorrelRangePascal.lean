import Ternary.SorrelColumnInverse

/-! A finite two-counter recurrence for the polynomial test. -/
namespace Ternary.SorrelRange
open Cycle Lift
set_option maxHeartbeats 14360000
set_option maxRecDepth 14366

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelColumn
def path : Nat → Nat → Rat → Rat
  | 0, _, _ => 1
  | _+1, 0, _ => 0
  | r+1, t+1, z => path r (t+1) z + z*path (r+1) t z
termination_by r t _ => r+t

def pass (r t : Nat) (z : Rat) := (1-z)^r*path r t z

theorem left (t : Nat) (z : Rat) : pass 0 t z=1 := by
  rw [pass,path,Rat.pow_zero,Rat.one_mul]

theorem right (r : Nat) (z : Rat) : pass (r+1) 0 z=0 := by
  rw [pass,path,Rat.mul_zero]

theorem split (r t : Nat) (z : Rat) :
    pass (r+1) (t+1) z=(1-z)*pass r (t+1) z+z*pass (r+1) t z := by
  unfold pass
  rw [path,Rat.pow_succ]
  grind

end Ternary.SorrelRange
