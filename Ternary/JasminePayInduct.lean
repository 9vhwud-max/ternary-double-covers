import Ternary.JasminePayPower

/-! Iterate all integer thresholds without a geometric loss. -/
namespace Ternary.JasminePay
open Cycle Lift
set_option maxHeartbeats 19040000
set_option maxRecDepth 19046

variable {Y S K P q h H X a b : Nat}
open JasmineDrift
theorem progress {J F : Nat → Nat} (t : 1≤q)
    (e : ∀ h, J h≤q*h*F h) (p : ∀ h, J (h+1)=J h+F h)
    (w : 1≤H) : H*(J 1)^q≤(J H)^q := by
  induction H with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero => exact Nat.le_of_eq (Nat.one_mul _)
    | succ k =>
      let h := k+1
      have b := ih (by omega)
      have a := Nat.mul_le_mul_left (h+1) b
      have z := power t (e h)
      rw [←p h] at z
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
      rw [Nat.mul_left_comm]
      exact Nat.le_trans a z

end Ternary.JasminePay
