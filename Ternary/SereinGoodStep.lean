import Ternary.SereinComboBook

/-! Successive factors with a tail allowance. -/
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
theorem square (x : Nat) : (x-2)*x≤(x-1)*(x-1) := by
  cases x with
  | zero => decide
  | succ x =>
    cases x with
    | zero => decide
    | succ y =>
      change y*(y+1+1)≤(y+1)*(y+1)
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega

theorem factor (n : Nat) :
    SereinBalance.gain n=4*N n*(N n-1) := by
  unfold SereinBalance.gain SereinBalance.high
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_assoc]

theorem step (n : Nat) :
    2*(N n-1)*room (n+1)≤(N (n+1)-1)*gain (n+1) := by
  have e : 2*(N n-1)=N (n+1)-2 := by
    unfold N
    rw [Nat.pow_succ]
    omega
  rw [e,factor]
  calc
    _ ≤ (N (n+1)-2)*SereinBalance.high (n+1) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 4*N (n+1)*((N (n+1)-2)*N (n+1)) := by unfold SereinBalance.high; ac_rfl
    _ ≤ 4*N (n+1)*((N (n+1)-1)*(N (n+1)-1)) :=
      Nat.mul_le_mul_left _ (square _)
    _ = _ := by ac_rfl

end Ternary.SereinGood
