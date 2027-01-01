import Ternary.SorrelMaskClasses

/-! Relating signed sums to integer class sizes. -/
namespace Ternary.SorrelMask
open Cycle Lift
set_option maxHeartbeats 14130000
set_option maxRecDepth 14136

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
open SorrelWalsh (W off edge)

open SorrelPanel (half halves)
open SorrelShape (mass)
open SorrelUniform (mag sample)
open SorrelTilt (dist)
open SorrelAxis (base chip rate)
open SorrelTilt (total)
open SorrelHolder (freshSum)
open SorrelWeight (correction)
open SorrelAbsolute (rho gain matchRate)
open SorrelCancel (cost)
open SorrelHolder (fresh)
theorem identity (d : L.Nodup) (h : e∈pairs L) (I : List α) (w : Code ι α)
    (u : Rat) (p : u=1 ∨ u= -1) :
    2*(classSize I w L e u : Rat)=
      ((L.length : Rat)-2)+u*freshSum I L w (fun _ => 1) e := by
  have b := SorrelHolder.remove d h (fun _ => 1)
  rw [SorrelSum.constant,Rat.mul_one,show (1:Rat)+1=2 by decide +kernel] at b
  unfold freshSum
  rw [classes,←b,←SorrelSum.scale,←SorrelSum.scale,←SorrelSum.plus]
  apply SorrelSum.same
  intro x _
  simp only [keep,decide_eq_true_eq]
  have s := sign I (w x) (w e.1) (w e.2)
  grind

end Ternary.SorrelMask
