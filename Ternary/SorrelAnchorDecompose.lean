import Ternary.SorrelCubeActive

/-! A local three-way split on an arbitrary payoff. -/
namespace Ternary.SorrelAnchor
open Cycle Lift
set_option maxHeartbeats 14230000
set_option maxRecDepth 14236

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
def applyAxis (H : Letter → Letter → Letter → Rat) (w : Code ι α) (i : α)
    (F : Pay ι) (x : ι) (e : ι×ι) :=
  H (w x i) (w e.1 i) (w e.2 i)*F x e

omit [DecidableEq ι] in
theorem factor (w : Code ι α) (i : α) (F : Pay ι) (b p : Rat) :
    applyAxis (localQ b (1+2*p)) w i F =
      fun x e => b^2*p*applyAxis edgeSign w i F x e+
        half*(block b (b^2*p) 0 w i F x e+block b (b^2*p) 1 w i F x e+
          block b (b^2*p) 2 w i F x e) := by
  funext x e
  unfold applyAxis block SorrelCube.frozen
  rw [SorrelFiber.piece]
  simp only [Rat.add_mul,Rat.mul_assoc]

end Ternary.SorrelAnchor
