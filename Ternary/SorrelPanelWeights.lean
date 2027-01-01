import Ternary.SorrelFourthBoundDouble

/-! Exclusion weights about an arbitrary ternary word. -/
namespace Ternary.SorrelPanel
open Cycle Lift
set_option maxHeartbeats 13930000
set_option maxRecDepth 13936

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
def letters : List Letter := [0,1,2]
def half : Rat := 1/2
theorem halves : 2*half=1 := by decide +kernel
theorem positive : 0≤half := by decide +kernel

def tax (a : Rat) (x t : Letter) := if x=t then a-half else half

def exempt (a : Rat) (x y t : Letter) := if t=y then 0 else tax a x t

theorem gross (a : Rat) (x : Letter) : tot letters (tax a x)=a+half := by
  have h : ∀ x : Letter, x=0 ∨ x=1 ∨ x=2 := by decide
  have u := h x
  simp only [letters,SorrelSum.cons,SorrelSum.empty,tax]
  grind

theorem net (a : Rat) (x y : Letter) :
    tot letters (exempt a x y)=if x=y then 1 else a := by
  have h : ∀ x : Letter, x=0 ∨ x=1 ∨ x=2 := by decide
  have u := h x
  have v := h y
  have r := halves
  simp only [letters,SorrelSum.cons,SorrelSum.empty,exempt,tax]
  grind

end Ternary.SorrelPanel
