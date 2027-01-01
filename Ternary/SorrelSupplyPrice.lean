import Ternary.SorrelSupplyAbsorb

/-! The budget for each moment. -/
namespace Ternary.SorrelSupply
open Cycle Lift
set_option maxHeartbeats 14480000
set_option maxRecDepth 14486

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
variable {Y X : Rat}
theorem priced (h : 0<b) (q : 1≤Y) (s : b^3*tar Y≤Y)
    (k : Bound a (9*(b^2*bulk*tar Y)^n)) :
    Bound ((Y^n)⁻¹*a) (bud n b) := by
  have v : 0<Y := by grind
  have u := k.mul (Bound.nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=n) v))))
  rw [Rat.mul_comm a] at u
  apply u.weaken
  have p := Rat.le_of_lt (Rat.inv_pos.mpr v)
  have r := Rat.mul_nonneg p
    (Rat.mul_nonneg (Rat.mul_nonneg (square b) (Rat.le_of_lt bulkPos)) (positive q))
  have t := powerLe r (absorb h v s) n
  rw [mulP Y⁻¹,invP] at t
  unfold bud
  rw [Rat.mul_assoc (9:Rat),Rat.mul_comm _ (Y^n)⁻¹]
  exact Rat.mul_le_mul_of_nonneg_left t (by decide)

end Ternary.SorrelSupply
