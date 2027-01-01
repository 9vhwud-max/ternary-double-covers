import Ternary.SorrelRestrictionRemainder

/-! The empty-subset point receives weight at least one half. -/
namespace Ternary.SorrelSample
open Cycle Lift
set_option maxHeartbeats 14380000
set_option maxRecDepth 14386

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelColumn
open SorrelRange (path pass)
theorem high (p : 0≤z) (q : z≤1/8) (k : 1≤r) :
    half≤pass r r z := by
  have u : z≤1 := Rat.le_trans q (by decide +kernel)
  have v := SorrelRestriction.loss p u r r
  have a : 0≤4*z := Rat.mul_nonneg (by decide) p
  have b : 4*z≤half := by
    have t : 4*((1:Rat)/8)=half := by decide +kernel
    grind
  have j := pDown a (Rat.le_trans b (by decide +kernel : half≤1)) k
  rw [Rat.pow_one,show (4:Rat)=2*2 by decide +kernel,mulP,mulP] at j
  have x := halves
  grind

end Ternary.SorrelSample
