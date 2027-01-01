import Ternary.SorrelFiberFees

/-! Absorbing its factors into the vertex and edge tests. -/
namespace Ternary.SorrelFiber
open Cycle Lift
set_option maxHeartbeats 14210000
set_option maxRecDepth 14216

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
variable {F : Pay ι}

theorem useMain (h : Cost L F a) (w : Code ι α) (i : α) :
    Cost L (fun x e => same (w e.1 i) (w e.2 i)*F x e) a := by
  have k := SorrelTests.absorb h (u:=fun _ => 1)
    (v:=fun e => same (w e.1 i) (w e.2 i))
    (fun _ => Bound.nonneg (by decide)) (fun _ => SorrelContrast.samePrice _ _)
  simpa only [Rat.one_mul] using k

theorem useFlip (h : Cost L F a) (w : Code ι α) (i : α) (t : Letter) :
    Cost L (fun x e => (xi t (w x i)*(xi t (w e.1 i)*same (w e.1 i) (w e.2 i)))*F x e) a := by
  apply SorrelTests.absorb h (fun _ => SorrelContrast.price t _)
  intro e
  simpa only [Rat.mul_one] using (SorrelContrast.price t (w e.1 i)).mul
    (SorrelContrast.samePrice (w e.1 i) (w e.2 i))

end Ternary.SorrelFiber
