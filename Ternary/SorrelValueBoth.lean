import Ternary.SorrelValueTails

/-! A two-sided pointwise majorant. -/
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
theorem both (p : 0<z) (m : Nat) :
    pass (96*m) (96*m) z≤cap^m*(z⁻¹)^m+cap^(96*m)*z^(4*(96*m)) := by
  rcases (Rat.le_total : z≤1 ∨ 1≤z) with h|h
  · have r : 0≤cap^(96*m)*z^(4*(96*m)) :=
      Rat.mul_nonneg (Rat.pow_nonneg capPos) (Rat.pow_nonneg (Rat.le_of_lt p))
    have := low p h m
    grind
  have r : 0≤cap^m*(z⁻¹)^m :=
    Rat.mul_nonneg (Rat.pow_nonneg capPos) (Rat.pow_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr p)))
  have := high m h
  grind

end Ternary.SorrelValue
