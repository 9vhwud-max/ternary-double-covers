import Ternary.SorrelAnchorPrice

/-! The mixed product with an initial block of signed coordinates. -/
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
def whole (I : List α) (w : Code ι α) (b s : Rat) (x : ι) (e : ι×ι) :=
  prodQ I (fun i => localQ b s (w x i) (w e.1 i) (w e.2 i))

def both (I J : List α) (w : Code ι α) (b s : Rat) (x : ι) (e : ι×ι) :=
  free I w x e*whole J w b s x e

omit [DecidableEq ι] in
theorem initial (J : List α) (w : Code ι α) (b s : Rat) :
    both [] J w b s=whole J w b s := by
  funext x e
  simp only [both,free,SorrelProduct.nil,Rat.one_mul]

omit [DecidableEq ι] in
theorem terminal (I : List α) (w : Code ι α) (b s : Rat) :
    both I [] w b s=free I w := by
  funext x e
  simp only [both,whole,SorrelProduct.nil,Rat.mul_one]

end Ternary.SorrelRim
