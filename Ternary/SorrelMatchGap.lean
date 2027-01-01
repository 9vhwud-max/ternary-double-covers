import Ternary.SorrelStretchMean

/-! Centering the overlap form. -/
namespace Ternary.SorrelMatch
open Cycle Lift
set_option maxHeartbeats 13980000
set_option maxRecDepth 13986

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
open SorrelStretch (inner col uniform)
def residual (I : List α) (x : α → Letter) (v : List Slot) :=
  col I x v-uniform I v

theorem exactGap (I : List α) (x y : α → Letter) (a : Rat) :
    inner I a (residual I x) (residual I y) =
      kernel I x y a-(SorrelRestrict.mean a)^I.length := by
  have b : inner I a (residual I x) (residual I y) =
      inner I a (col I x) (col I y) - inner I a (col I x) (uniform I) -
        inner I a (uniform I) (col I y) + inner I a (uniform I) (uniform I) := by
    unfold inner residual
    rw [←SorrelSum.minus,←SorrelSum.minus,←SorrelSum.plus]
    apply SorrelSum.same
    intro v _
    grind
  rw [b,SorrelStretch.both,SorrelStretch.one,SorrelStretch.sym I a (uniform I),
    SorrelStretch.one,SorrelStretch.noneFixed]
  grind

end Ternary.SorrelMatch
