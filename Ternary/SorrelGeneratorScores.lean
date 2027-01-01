import Ternary.SorrelCornerLinear

/-! The local mark for a selected axis. -/
namespace Ternary.SorrelGenerator
open Cycle Lift
set_option maxHeartbeats 14280000
set_option maxRecDepth 14286

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
open SorrelLift (twist side localQ)
open SorrelRim (whole)
open SorrelShape (mass)
open SorrelTravel (tri Pay)
open SorrelThin (flux)
open SorrelCorner (Bitset choices sets deg emptySet evalQ)
def mark (b : Rat) (x y : Letter) (t : Bool) :=
  side b x y * (if t then twist x y else 1)

def score (I : List α) (w : Code ι α) (b : Rat) (x y : ι) (v : Bitset) :=
  across (fun i => mark b (w x i) (w y i)) I v

theorem absent (I : List α) (w : Code ι α) (b : Rat) (x y : ι) :
    score I w b x y (emptySet I.length)=kernel I (w x) (w y) (b*half) := by
  unfold score emptySet kernel
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [List.length_cons,List.replicate_succ,across,SorrelProduct.cons,ih]
    simp only [mark,Bool.false_eq_true,ite_false,Rat.mul_one,side]

theorem factor (b s : Rat) (x y z : Letter) :
    mark b x y false*mark b x z false+s*(mark b x y true*mark b x z true)=
      localQ b s x y z := by
  simp only [mark,Bool.false_eq_true,ite_false,ite_true,localQ]
  grind

end Ternary.SorrelGenerator
