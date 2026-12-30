import Ternary.MeadowpipitRange

/-! Advancing a threshold by one quarter-scale step. -/
namespace Ternary.Meadowpipit
open Cycle Lift
set_option maxHeartbeats 6500000
set_option maxRecDepth 6506

open Browncap Kingrail

theorem cost (j : Nat) :
    2^j*D (j+1+1) ≤ 591*(2^(j+1))*2^(j+1) := by
  calc
    _ ≤ 2^j*(591*2^(j+1+1)) := Nat.mul_le_mul_left _ (Kingrail.width _)
    _ = _ := by rw [Nat.pow_succ,Nat.pow_succ]; grind

theorem advance {j K c x y : Nat} (k : K = 2^(j+1))
    (o : 32 ≤ y) (q : 4*x+32 ≤ 5*y)
    (a : After K c x) : After K (c+591) y := by
  subst K
  intro n h
  have m := cost j
  rw [Nat.add_mul,Nat.add_mul] at h
  obtain ⟨u,r⟩ := Nat.exists_eq_add_of_le
    (show 2^j*D (j+1+1) ≤ n by omega)
  have e : 2*(2^(j+1)) = 2^(j+1+1) := by rw [Nat.pow_succ 2 (j+1),Nat.mul_comm]
  have b := a u (by omega)
  rw [e] at b
  have s : 4*2^j = 2^(j+1+1) := by rw [Nat.pow_succ,Nat.pow_succ]; grind
  rw [e,r,Nat.add_comm _ u]
  exact block_step s o q b

end Ternary.Meadowpipit
