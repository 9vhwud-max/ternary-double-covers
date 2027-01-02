import Ternary.HyacinthShellEach

/-! A quadratic potential and its linear consequence. -/
namespace Ternary.HyacinthIdentity
open Cycle Lift
set_option maxHeartbeats 18300000
set_option maxRecDepth 18306

open Lower Chart
variable {q m d H Y Z : Nat}
open HyacinthScale
open HyacinthAtom
open HyacinthShell
def Potential (q Y Z H D S : Nat) :=
  Y*H*(H+1)*S+H*q*Z ≤ Y*q*D+H^2*q*Z

theorem linear {D S : Nat} (p : Potential q Y Z (H+1) D S)
    (c : Y*D≤(H+1)*Z) : Y*(H+2)*S ≤ (H+1)*q*Z := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos H)
  unfold Potential at p
  have e := Nat.mul_le_mul_left q c
  grind

end Ternary.HyacinthIdentity
