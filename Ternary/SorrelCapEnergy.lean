import Ternary.SorrelCapLength

/-! The long-range pair and diagonal bounds. -/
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
theorem split (I : List α) (w : Code ι α) (d : L.Nodup) (a : Rat) :
    energy I w L a = L.length+SorrelShape.mass I w L a := by
  unfold energy
  rw [SorrelExchange.diagonal d (fun e => kernel I (w e.1) (w e.2) a)]
  simp only [SorrelSeries.eq,SorrelSum.constant,Rat.mul_one,SorrelShape.mass]

theorem upper (h : Sep I w L) (d : L.Nodup) (p : half≤a) :
    energy I w L a≤L.length*(2*(a+half)^I.length) :=
  SorrelSum.cap fun x _ => SorrelRadial.rowBound h d p (w x)

theorem long (h : Sep I w L) (d : L.Nodup) (p : half≤a) :
    SorrelShape.mass I w L a≤L.length*(2*(a+half)^I.length) := by
  have r := upper h d p
  rw [split I w d] at r
  have q : 0≤(L.length : Rat) := Rat.natCast_nonneg
  grind

theorem middle (h : Sep I w L) (d : L.Nodup) :
    SorrelShape.mass I w L half ≤ L.length := by
  have r := upper h d (Rat.le_refl (a:=half))
  rw [split I w d,show half+half=1 by decide +kernel,oneP] at r
  grind

end Ternary.SorrelCap
