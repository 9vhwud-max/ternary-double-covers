import Ternary.SorrelPriceRejected

/-! The three-term propagation rule. -/
namespace Ternary.SorrelPrice
open Cycle Lift
set_option maxHeartbeats 14410000
set_option maxRecDepth 14416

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
theorem step (L : List ι) (z f : ι → Rat) (r t j : Nat) :
    reject L z f (r+1) (t+1) j=reject L z f r (t+1) j-
      reject L z f r (t+1) (j+1)+reject L z f (r+1) t (j+1) := by
  unfold reject
  rw [←SorrelSum.minus,←SorrelSum.plus]
  apply SorrelSum.same
  intro v _
  rw [SorrelRestriction.complement,Rat.pow_succ]
  grind

theorem three (h : Bound a d) (k : Bound b d) (j : Bound c d) :
    Bound (a-b+c) (3*d) := by
  rw [Rat.sub_eq_add_neg,show 3*d=d+d+d by grind]
  exact (h.add k.neg).add j

end Ternary.SorrelPrice
