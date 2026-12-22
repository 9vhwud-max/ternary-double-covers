import Ternary.MintEntropy
import Ternary.KiteIncidence

/-! An incidence bound linear in the number of ordinary boxes times the
logarithm of that number, rather than its square. -/
namespace Ternary.MintEntropy
open Lower Chart DawnMix
set_option maxHeartbeats 2000000
variable {D : Nat} {A M : List (Box D)}

theorem risk (h : Mixed A M) (k : Nat) (s : A.length ≤ 2^k)
    {g : Nat} (p : A.length+M.length+g ≤ 2^D) :
    4*Kite.risk M + 2^D*(3*A.length+6*g) ≤ 2^D*(3*k*A.length) := by
  have a := bound (A:=A) (fun t => by have := h t;omega) k s
  have := Kite.joint h
  have := Nat.mul_le_mul_left (2^D) p
  grind

theorem gap (h : Mixed A M) (k : Nat) (s : A.length ≤ 2^k)
    {g : Nat} (p : A.length+M.length+g ≤ 2^D) :
    A.length+2*g ≤ k*A.length := by
  have a := risk h k s p
  have z : 2^D*(3*A.length+6*g) ≤ 2^D*(3*k*A.length) := by omega
  have t := Nat.le_of_mul_le_mul_left z (Nat.two_pow_pos _)
  rw [Nat.mul_assoc] at t;omega

end Ternary.MintEntropy
