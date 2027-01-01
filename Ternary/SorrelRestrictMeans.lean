import Ternary.SorrelRestrictMass

/-! Against an independent uniform letter. -/
namespace Ternary.SorrelRestrict
open Cycle Lift
set_option maxHeartbeats 13960000
set_option maxRecDepth 13966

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
theorem one (a : Rat) (x : Letter) :
    tot alphabet (fun t => cost a t*(keep x t*avg t))=mean a := by
  have p : ∀ u : Letter, 0=u ∨ 1=u ∨ 2=u := by decide
  have g := p x
  have r := thirds
  simp only [alphabet,SorrelSum.cons,SorrelSum.empty,cost,keep,avg,mean]
  grind

theorem noneFixed (a : Rat) :
    tot alphabet (fun t => cost a t*(avg t*avg t))=mean a := by
  have r := thirds
  simp only [alphabet,SorrelSum.cons,SorrelSum.empty,cost,avg,mean]
  grind

end Ternary.SorrelRestrict
