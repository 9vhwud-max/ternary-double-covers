import Ternary.FlareCutEven
import Ternary.KiteCorePrice

/-! A size-only bound on the second digit of a balanced list. -/
namespace Ternary.LimeHalf
variable {d : Nat}

theorem density {L : List (Box d)} (p : ∀ t, tally L t % 2 = 0) :
    6*CometCore.weight L ≤ 2^d*(L.length*(L.length+1)) := by
  have a := FlareCut.densityEven p
  have b := Nat.mul_le_mul_left (2^d) (KiteCore.cap L)
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 2] at b
  rw [Nat.mul_add] at a
  rw [Nat.mul_add L.length,Nat.mul_one,Nat.mul_add]
  omega

end Ternary.LimeHalf
