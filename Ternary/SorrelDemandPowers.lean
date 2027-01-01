import Ternary.SorrelOriginRetain

/-! Transporting powers and inverses of the point. -/
namespace Ternary.SorrelDemand
open Cycle Lift
set_option maxHeartbeats 14440000
set_option maxRecDepth 14446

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
theorem powers (x : Rat) (n j : Nat) : (x^n)^j=(x^j)^n := by
  rw [←pMul,Nat.mul_comm,pMul]

theorem round (k : Rat) (n j : Nat) (v : Bitset) :
    weight k n v^j=weight (k^j) n v := by
  unfold weight
  rw [mulP,invP,powers k n j,powers (k^4) (deg v) j,powers k 4 j]

theorem inverse (k : Rat) (n : Nat) (v : Bitset) :
    weight k⁻¹ n v=(weight k n v)⁻¹ := by
  unfold weight
  rw [invP,invP,invP,Rat.inv_mul_rev,Rat.mul_comm]

end Ternary.SorrelDemand
