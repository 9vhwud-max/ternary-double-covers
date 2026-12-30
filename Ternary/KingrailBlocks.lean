import Ternary.JuniperwingCount

/-! Block widths with an exact dimension potential. -/
namespace Ternary.Kingrail
open Cycle Lift
set_option maxHeartbeats 6470000
set_option maxRecDepth 6476

open Palehead Maskedowl Wrenlet
variable {d : Nat}

/-- Halve a product of consecutive integers. -/
def quota (h : Nat) := (h+3)*(h+4)/2

def block (h : Nat) := 3*(quota h)^2

def D : Nat → Nat
  | 0 => 0
  | h+1 => D h + D h + block h

theorem even_quota (h : Nat) : 2*quota h = (h+3)*(h+4) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have e : (h+1+3)*(h+1+4) = (h+3)*(h+4) + 2*(h+4) := by grind
    unfold quota at *
    rw [e]
    omega

theorem paid (h : Nat) : 1 ≤ quota h := by
  have a := even_quota h
  have b := Nat.mul_le_mul (show 3 ≤ h+3 by omega) (show 4 ≤ h+4 by omega)
  omega

def tail (h : Nat) := 3*h^4 + 54*h^3 + 399*h^2 + 1476*h + 2364

theorem roll (h : Nat) : tail (h+1) + 4*block h = 2*tail h := by
  have e := even_quota h
  have m := congrArg (fun n : Nat => n*n) e
  unfold block tail
  grind

theorem identity (h : Nat) : 4*D h + tail h = 2364*2^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have k := roll h
    rw [D,Nat.pow_succ]
    omega

theorem width (h : Nat) : D h ≤ 591*2^h := by
  have a := identity h
  omega

end Ternary.Kingrail
