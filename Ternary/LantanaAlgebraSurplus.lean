import Ternary.LantanaAlgebraOdd

/-! Propagate a strict weighted surplus through one step. -/
namespace Ternary.LantanaAlgebra
open Cycle Lift
set_option maxHeartbeats 19870000
set_option maxRecDepth 19876

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder

theorem surplus {D : Nat} (ha : 2≤a) (e : a=D*c^(2*k))
    (h : oddWidth a*D*s<g) :
    D*spend c k (oddWidth a) g s < g*oddWidth a := by
  have v := Nat.mul_lt_mul_of_pos_left h (show 0<a-1 by omega)
  exact calc
    _ = a*g+(a-1)*(oddWidth a*D*s) := by
      rw [spend,Nat.mul_add,odd_cost]
      congr 1
      · rw [e]; ac_rfl
      · ac_rfl
    _ < a*g+(a-1)*g := Nat.add_lt_add_left v _
    _ = _ := by rw [← Nat.add_mul,show a+(a-1)=oddWidth a by unfold oddWidth; omega,
      Nat.mul_comm]

end Ternary.LantanaAlgebra
