import Ternary.SorrelStretchLift

/-! Two tensor identities for the mean vector. -/
namespace Ternary.SorrelStretch
open Cycle Lift
set_option maxHeartbeats 13970000
set_option maxRecDepth 13976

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
open SorrelPanel (letters half halves)
open SorrelCap (energy)
open SorrelRestrict (cost keep avg)
theorem one (I : List α) (x : α → Letter) (a : Rat) :
    inner I a (col I x) (uniform I) = (SorrelRestrict.mean a)^I.length := by
  unfold col uniform
  rw [expand]
  simp only [SorrelRestrict.one,SorrelProduct.eqConst]

theorem noneFixed (I : List α) (a : Rat) :
    inner I a (uniform I) (uniform I) = (SorrelRestrict.mean a)^I.length := by
  unfold uniform
  rw [expand]
  simp only [SorrelRestrict.noneFixed,SorrelProduct.eqConst]

theorem sym (I : List α) (a : Rat) (F G : List Slot → Rat) :
    inner I a F G=inner I a G F := by
  apply SorrelSum.same
  intro v _
  rw [Rat.mul_comm (F v) (G v)]

end Ternary.SorrelStretch
