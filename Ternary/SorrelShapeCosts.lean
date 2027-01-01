import Ternary.SorrelCensusBill

/-! Expanding the two ticket systems. -/
namespace Ternary.SorrelShape
open Cycle Lift
set_option maxHeartbeats 13910000
set_option maxRecDepth 13916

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
open SorrelChamber (stub weight ticket)
variable [DecidableEq ι]
omit [DecidableEq ι] in
theorem count (I : List α) (a : Rat) (w : Code ι α) (e : ι×ι) :
    tot (words alphabet I.length) (across (stub a w e) I) =
      kernel I (w e.1) (w e.2) a := by
  rw [SorrelProduct.expand]
  simp only [stub,SorrelChamber.value,kernel]

theorem cost (I : List α) (a : Rat) :
    tot (words alphabet I.length) (across (fun _ => weight a) I)=(1+a)^I.length := by
  rw [SorrelProduct.expand]
  simp only [SorrelChamber.total,SorrelProduct.eqConst]

end Ternary.SorrelShape
