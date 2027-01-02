import Ternary.LantanaLadderCover

/-! An odd sampling width has a factored number of forward pairs. -/
namespace Ternary.LantanaAlgebra
open Cycle Lift
set_option maxHeartbeats 19870000
set_option maxRecDepth 19876

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder

def oddWidth (a : Nat) := 2*(a-1)+1

theorem odd_eq (ha : 0<a) : oddWidth a+1=2*a := by unfold oddWidth; omega

theorem odd_cost (a : Nat) : FreesiaScale.cost (oddWidth a) = (a-1)*oddWidth a := by
  have h := FreesiaScale.cost_eq (oddWidth a)
  have e : oddWidth a^2=2*((a-1)*oddWidth a)+oddWidth a := by
    rw [Nat.pow_two]
    exact calc
      _ = (2*(a-1)+1)*oddWidth a := rfl
      _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

end Ternary.LantanaAlgebra
