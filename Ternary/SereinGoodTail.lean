import Ternary.SereinGoodStep

/-! Monotonicity of the discounted product. -/
namespace Ternary.SereinGood
open Cycle Lift
set_option maxHeartbeats 11450000
set_option maxRecDepth 11456

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {U : G k → V d} {v : V d}
open SereinEntry (Linear Free Iso Orth Frame)
variable {P : V d → G n}
open SereinTail (Probe Good)
open SereinClean (Family Valid rating)
open SereinTable (rows)
open SereinDrop (projected)
open SereinOrth (prod)
open SereinBalance (gain room)
def Safe (a b n : Nat) :=
  a*N n*prod room n≤b*(N n-1)*prod gain n

theorem carry {a b : Nat} (h : Safe a b n) : Safe a b (n+1) := by
  have z : N (n+1)=N n*2 := Nat.pow_succ _ _
  unfold Safe at h ⊢
  rw [prod,prod]
  calc
    _ = a*N n*prod room n*(2*room (n+1)) := by rw [z]; ac_rfl
    _ ≤ b*(N n-1)*prod gain n*(2*room (n+1)) := Nat.mul_le_mul_right _ h
    _ = b*prod gain n*(2*(N n-1)*room (n+1)) := by ac_rfl
    _ ≤ b*prod gain n*((N (n+1)-1)*gain (n+1)) :=
        Nat.mul_le_mul_left _ (step n)
    _ = _ := by ac_rfl

theorem weaken {a b : Nat} (h : Safe a b n) :
    a*prod room n≤b*prod gain n := by
  apply Nat.le_of_mul_le_mul_right _ (SereinBalance.pos n)
  calc
    _ = a*N n*prod room n := by ac_rfl
    _ ≤ b*(N n-1)*prod gain n := h
    _ ≤ b*N n*prod gain n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = _ := by ac_rfl

end Ternary.SereinGood
