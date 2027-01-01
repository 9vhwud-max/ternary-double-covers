import Ternary.SorrelSeparateRight

/-! A signed remainder in shifted moments. -/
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
def moment (L : List ι) (z f : ι → Rat) (j : Nat) :=
  tot L fun v => z v^j*f v

def reject (L : List ι) (z f : ι → Rat) (r t j : Nat) :=
  tot L fun v => z v^j*(1-pass r t (z v))*f v

theorem noneLeft (L : List ι) (z f : ι → Rat) (t j : Nat) :
    reject L z f 0 t j=0 := by
  unfold reject
  rw [SorrelSum.same (g:=fun _ => 0),SorrelSum.zero]
  intro v _
  rw [SorrelRange.left]
  grind

theorem noneRight (L : List ι) (z f : ι → Rat) (r j : Nat) :
    reject L z f (r+1) 0 j=moment L z f j := by
  unfold reject moment
  apply SorrelSum.same
  intro v _
  rw [SorrelRange.right]
  grind

end Ternary.SorrelPrice
