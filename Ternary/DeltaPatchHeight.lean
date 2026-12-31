import Ternary.DeltaScoreRate

/-! Explicit logarithmic slack for any requested exponent. -/
namespace Ternary.DeltaPatch
open Cycle Lift
set_option maxHeartbeats 10110000
set_option maxRecDepth 10116

variable {p q h n : Nat}
def levels (p : Nat) := 2^(p+5)

theorem room (p : Nat) : p*(p+8)≤levels p := by
  induction p with
  | zero => exact Nat.zero_le _
  | succ p ih =>
    have s : levels (p+1)=levels p*2 := Nat.pow_succ 2 (p+5)
    have m : 9≤levels p :=
      Nat.le_trans (show 9≤2^5 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    have t : 2*p+9≤levels p := by
      by_cases v : p=0
      · omega
      rw [Nat.mul_add] at ih
      have z : 0<p*p := Nat.mul_pos (by omega) (by omega)
      by_cases w : p=1
      · subst p; decide
      omega
    rw [s,show p+1+8=p+8+1 by omega,Nat.add_mul,Nat.one_mul,Nat.mul_add p (p+8)]
    omega

theorem fit (p : Nat) : levels p+2≤2^(p+6) := by
  have s := DeltaScore.enough (p+5)
  unfold levels
  rw [show p+6=p+5+1 by omega,Nat.pow_succ 2 (p+5)]
  omega

end Ternary.DeltaPatch
