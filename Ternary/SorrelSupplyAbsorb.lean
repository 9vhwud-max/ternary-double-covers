import Ternary.SorrelCombinedTrap

/-! A pointwise transfer penalty. -/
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
def bulk : Rat := 3*half
def tar (Y : Rat) := 1+((121:Rat)/500)*(Y^4-1)
def bud (n : Nat) (b : Rat) := 9*(bulk*b⁻¹)^n

theorem bulkPos : 0<bulk := by decide +kernel

theorem budget (n : Nat) (h : 0<b) : 0≤bud n b :=
  Rat.mul_nonneg (by decide)
    (Rat.pow_nonneg (Rat.le_of_lt (Rat.mul_pos bulkPos (Rat.inv_pos.mpr h))))

theorem positive (h : 1≤Y) : 0≤tar Y := by
  have p := pOne h 4
  have q := Rat.mul_nonneg (show 0≤(121:Rat)/500 by decide +kernel)
    (show 0≤Y^4-1 by grind)
  unfold tar
  grind

theorem absorb (h : 0<b) (q : 0<Y) (s : b^3*tar Y≤Y) :
    Y⁻¹*(b^2*bulk*tar Y)≤bulk*b⁻¹ := by
  have t := Rat.mul_le_mul_of_nonneg_left s
    (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (Rat.inv_pos.mpr q) bulkPos) (Rat.inv_pos.mpr h)))
  have x := cancelInv h
  have y := cancelInv q
  grind

end Ternary.SorrelSupply
