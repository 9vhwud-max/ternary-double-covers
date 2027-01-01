import Ternary.SorrelDemandEvaluation

/-! Inverse and positive powers for the two tails. -/
namespace Ternary.SorrelValue
open Cycle Lift
set_option maxHeartbeats 14450000
set_option maxRecDepth 14456

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelRange (pass)
open SorrelColumn
open SorrelSum (tot)
open SorrelCorner (Bitset choices sets deg emptySet evalQ)
open SorrelPrice (moment)
open SorrelTransfer (probe Band)
open SorrelSigned (cap capPos capLe)
variable {k : Rat} {U V : Bitset → Rat} {R : Nat}
open SorrelOrigin (weight)
theorem low (p : 0<z) (q : z≤1) (m : Nat) :
    pass (96*m) (96*m) z≤cap^m*(z⁻¹)^m := by
  apply Rat.le_of_mul_le_mul_left (c:=z^m) _ (Rat.pow_pos p)
  rw [←Rat.mul_assoc (z^m),Rat.mul_comm (z^m) (cap^m),Rat.mul_assoc,←mulP,cancelInv p,oneP,Rat.mul_one]
  exact SorrelSigned.low (Rat.le_of_lt p) q m

theorem high (m : Nat) (q : 1≤z) :
    pass (96*m) (96*m) z≤cap^(96*m)*z^(4*(96*m)) := by
  rw [pMul z 4]
  exact SorrelSeparate.high m q

end Ternary.SorrelValue
