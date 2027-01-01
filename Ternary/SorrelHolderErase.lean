import Ternary.SorrelHolderDelete

/-! Exact correction on a repeated index. -/
namespace Ternary.SorrelHolder
open Cycle Lift
set_option maxHeartbeats 14050000
set_option maxRecDepth 14056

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
theorem vanish (I : List α) (x y z : α → Letter) (p : x=y ∨ x=z) :
    sign3 I x y z=1 := by
  unfold sign3
  rw [SorrelProduct.same (g:=fun _ => 1),SorrelProduct.eqConst,oneP]
  intro i _
  unfold SorrelGradient.cross
  split <;> grind

def freshSum (I : List α) (L : List ι) (w : Code ι α) (f : ι → Rat) (e : ι×ι) :=
  tot L (fun x => if fresh x e then f x*sign3 I (w x) (w e.1) (w e.2) else 0)

theorem erase (d : L.Nodup) (h : e∈pairs L)
    (I : List α) (w : Code ι α) (f : ι → Rat) :
    freshSum I L w f e=total I L w f e-(f e.1+f e.2) := by
  unfold freshSum total
  rw [remove d h (fun x => f x*sign3 I (w x) (w e.1) (w e.2)),
    vanish _ _ _ _ (Or.inl rfl),vanish _ _ _ _ (Or.inr rfl),Rat.mul_one,Rat.mul_one]

end Ternary.SorrelHolder
