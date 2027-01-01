import Ternary.SorrelRadialColumn

/-! A uniform bound about an arbitrary centre. -/
namespace Ternary.SorrelRadial
open Cycle Lift
set_option maxHeartbeats 13940000
set_option maxRecDepth 13946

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
theorem price (I : List α) (v : α → Letter) (a : Rat) :
    tot (words letters I.length) (across (fun i => SorrelPanel.tax a (v i)) I) =
      (a+half)^I.length := by
  rw [SorrelProduct.expand]
  simp only [SorrelPanel.gross,SorrelProduct.eqConst]

theorem rowBound (h : Sep I w L) (d : L.Nodup) (p : half≤a) (v : α → Letter) :
    tot L (fun x => kernel I v (w x) a) ≤ 2*(a+half)^I.length := by
  have k := SorrelSum.mono (L:=words letters I.length)
    (fun _ t => per h d p v (SorrelCollision.size t))
  rw [swap,SorrelSum.scale,price] at k
  simp only [scan] at k
  exact k

end Ternary.SorrelRadial
