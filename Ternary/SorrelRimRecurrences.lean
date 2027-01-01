import Ternary.SorrelRimHybrid

/-! Moving the next axis into either block. -/
namespace Ternary.SorrelRim
open Cycle Lift
set_option maxHeartbeats 14240000
set_option maxRecDepth 14246

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable [DecidableEq ι] {w : Code ι α} {x y z : ι} {e q : ι×ι}

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
open SorrelTravel (Pay tri)
open SorrelTruncate (avoid allow)
open SorrelTests (Cost test)

open SorrelLift (twist side localQ mult unitPrice)
open SorrelContrast (same xi live pay plusFee minusFee)
open SorrelWitness (edgeSign free)
variable {F : Pay ι} {r : Rat}
open SorrelCube (block)
open SorrelAnchor (applyAxis)
omit [DecidableEq ι] in
theorem advance (I J : List α) (w : Code ι α) (b s : Rat) (i : α) :
    both (i::I) J w b s=applyAxis edgeSign w i (both I J w b s) := by
  funext x e
  unfold both free applyAxis
  rw [SorrelProduct.cons,Rat.mul_assoc]

omit [DecidableEq ι] in
theorem peel (I J : List α) (w : Code ι α) (b s : Rat) (i : α) :
    both I (i::J) w b s=applyAxis (localQ b s) w i (both I J w b s) := by
  funext x e
  unfold both whole applyAxis
  rw [SorrelProduct.cons]
  grind

end Ternary.SorrelRim
