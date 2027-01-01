import Ternary.SorrelFiberTests

/-! Expanding the binary coupling at its actual price. -/
namespace Ternary.SorrelCube
open Cycle Lift
set_option maxHeartbeats 14220000
set_option maxRecDepth 14226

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
def frozen (b r : Rat) (t : Letter) (w : Code ι α) (i : α) (F : Pay ι) (x : ι)
    (e : ι×ι) :=
  pay b r t (w x i) (w e.1 i) (w e.2 i)*F x e

theorem localCost (h : Cost L F a) (j : 1≤b) (p : r≤b)
    (w : Code ι α) (i : α) (t : Letter) :
    Cost L (frozen b r t w i F) ((b^2-r)*a) := by
  obtain ⟨l,u,k⟩ := SorrelFiber.price j p
  have h₁ := SorrelTests.scale h (Bound.nonneg l)
  have h₂ := SorrelTests.scale (SorrelFiber.useMain h w i) (Bound.nonneg u)
  have h₃ := SorrelTests.scale (SorrelFiber.useFlip h w i t) (Bound.nonneg k).neg
  have s := SorrelTests.add (SorrelTests.add h₁ h₂) h₃
  rw [←Rat.add_mul,←Rat.add_mul,SorrelFiber.bill] at s
  unfold frozen pay
  simpa only [Rat.add_mul,Rat.mul_assoc] using s

end Ternary.SorrelCube
