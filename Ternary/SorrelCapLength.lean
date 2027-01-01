import Ternary.SorrelRadialEstimate

/-! A cardinality bound at radius one. -/
namespace Ternary.SorrelCap
open Cycle Lift
set_option maxHeartbeats 13950000
set_option maxRecDepth 13956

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
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
open SorrelDoubleton (alphabet)

variable {f g k : α → β → Rat} {V : List β}
open SorrelCollision (meeting)
open SorrelPanel (letters half halves)
variable [DecidableEq ι]
theorem ones (I : List α) (x y : α → Letter) : kernel I x y 1=1 := by
  simp only [kernel,ite_self,SorrelProduct.eqConst,oneP]

theorem simple (h : Sep I w L) (d : L.Nodup) :
    (L.length : Rat)≤2*(1+half)^I.length := by
  have g := SorrelRadial.rowBound h d (by decide +kernel : half≤1) (fun _ => 0)
  simpa only [ones,SorrelSum.constant,Rat.mul_one] using g

def energy (I : List α) (w : Code ι α) (L : List ι) (a : Rat) :=
  tot L (fun x => tot L (fun y => kernel I (w x) (w y) a))

end Ternary.SorrelCap
