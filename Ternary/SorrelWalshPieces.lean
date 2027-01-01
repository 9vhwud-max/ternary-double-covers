import Ternary.SorrelPhaseDot

/-! Weighted columns and their diagonal. -/
namespace Ternary.SorrelWalsh
open Cycle Lift
set_option maxHeartbeats 13840000
set_option maxRecDepth 13846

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
open SorrelGradient (phase row sign2 sign3)
open SorrelPhase (atom dot)
variable [DecidableEq ι]
def W (I : List α) (L : List ι) (w : Code ι α) (f : ι → Rat) (v : List Slot) :=
  tot L (fun x => f x*row I (w x) v)

def edge (f : ι → Rat) (e : ι×ι) := f e.1*f e.2

def off (I : List α) (L : List ι) (w : Code ι α) (f : ι → Rat) (v : List Slot) :=
  tot (pairs L) (fun e => edge f e*atom I w e v)

omit [DecidableEq ι] in
theorem diag (I : List α) (L : List ι) (w : Code ι α) (f : ι → Rat) (v : List Slot) :
    tot L (fun x => f x*row I (w x) v*(f x*row I (w x) v))=tot L (fun x => f x^2) := by
  apply SorrelSum.same
  intro x _
  have r := SorrelPhase.rowSq I (w x) v
  grind

end Ternary.SorrelWalsh
