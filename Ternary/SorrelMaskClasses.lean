import Ternary.SorrelSignsWitness

/-! Counting the two signs on the remaining occurrences. -/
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
theorem sign (I : List α) (x y z : α → Letter) :
    sign3 I x y z=1 ∨ sign3 I x y z= -1 := by
  unfold sign3
  induction I with
  | nil => exact Or.inl rfl
  | cons i I ih =>
    rw [SorrelProduct.cons]
    unfold SorrelGradient.cross at *
    split <;> grind

def keep (I : List α) (w : Code ι α) (e : ι×ι) (u : Rat) (x : ι) :=
  decide (fresh x e ∧ sign3 I (w x) (w e.1) (w e.2)=u)

def classSize (I : List α) (w : Code ι α) (L : List ι) (e : ι×ι) (u : Rat) :=
  (L.filter (keep I w e u)).length

theorem classes (I : List α) (w : Code ι α) (L : List ι) (e : ι×ι) (u : Rat) :
    (classSize I w L e u : Rat) = tot L (fun x => if keep I w e u x then 1 else 0) := by
  rw [← SorrelExchange.takeIf L (keep I w e u) (fun _ => 1),SorrelSum.constant,Rat.mul_one]
  rfl

end Ternary.SorrelMask
