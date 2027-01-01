import Ternary.SorrelValueBoth

/-! Summing the two-sided majorant. -/
namespace Ternary.SorrelReduction
open Cycle Lift
set_option maxHeartbeats 14460000
set_option maxRecDepth 14466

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
theorem summed (p : 0<k) (n m : Nat) (h : ∀ v, 0≤V v) :
    probe (sets n) (weight k n) V (96*m) ≤
      cap^m*moment (sets n) (weight k⁻¹ n) V m+
      cap^(96*m)*moment (sets n) (weight k n) V (4*(96*m)) := by
  unfold probe moment
  rw [←SorrelSum.scale,←SorrelSum.scale,←SorrelSum.plus]
  apply SorrelSum.mono
  intro v _
  rw [SorrelDemand.inverse,←Rat.mul_assoc,←Rat.mul_assoc,←Rat.add_mul]
  exact Rat.mul_le_mul_of_nonneg_right (SorrelValue.both (SorrelOrigin.positive p n v) m) (h _)

end Ternary.SorrelReduction
