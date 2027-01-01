import Ternary.SorrelContrastBinary

/-! Three rank-one terms on the restricted alphabet. -/
namespace Ternary.SorrelContrast
open Cycle Lift
set_option maxHeartbeats 14200000
set_option maxRecDepth 14206

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable  {w : Code ι α} {x y z : ι} {e q : ι×ι}

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
open SorrelWitness (edgeSign free)
open SorrelLift (twist side localQ mult unitPrice)
def plusFee (b : Rat) := (b-1)^2*half
def minusFee (b : Rat) := (b^2-1)*half

def pay (b r : Rat) (t x y z : Letter) :=
  (b-r)+plusFee b*same y z+
    (-(minusFee b))*(xi t x*(xi t y*same y z))

theorem split (b r : Rat) (t x y z : Letter) :
    live t x y z*pay b r t x y z=live t x y z*unitPrice b r x y z := by
  unfold live
  split
  · next h =>
    have k := xiRule t x y h.1 h.2.1
    have q := halves
    unfold pay plusFee minusFee same unitPrice
    rw [Rat.one_mul,Rat.one_mul]
    by_cases u : y=z
    · rw [ite_eq_left u,ite_eq_left u]
      by_cases s : x=y <;> grind
    rw [ite_eq_right u,ite_eq_right u]
    grind
  rw [Rat.zero_mul,Rat.zero_mul]

end Ternary.SorrelContrast
