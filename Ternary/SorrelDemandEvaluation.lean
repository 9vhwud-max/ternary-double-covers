import Ternary.SorrelDemandPowers

/-! The scaled generating polynomial as a shifted moment. -/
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
theorem momentId (k : Rat) (n : Nat) (U : Bitset → Rat) (j : Nat) :
    moment (sets n) (weight k n) U j =
      ((k^j)^n)⁻¹*evalQ n U ((k^j)^4) := by
  unfold moment evalQ
  rw [←SorrelSum.scale]
  apply SorrelSum.same
  intro v _
  rw [round,weight]
  grind

theorem negative (k : Rat) (n : Nat) (U : Bitset → Rat) (j : Nat) :
    moment (sets n) (weight k⁻¹ n) U j =
      (k^j)^n*evalQ n U (((k^j)⁻¹)^4) := by
  rw [momentId,invP,invP,Rat.inv_inv]

end Ternary.SorrelDemand
