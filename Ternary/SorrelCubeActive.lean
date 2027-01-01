import Ternary.SorrelCubeRestricted

/-! Retaining that price when the whole list is filtered. -/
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
def block (b r : Rat) (t : Letter) (w : Code ι α) (i : α) (F : Pay ι) (x : ι)
    (e : ι×ι) :=
  live t (w x i) (w e.1 i) (w e.2 i)*frozen b r t w i F x e

omit [DecidableEq ι] in
theorem castLive (w : Code ι α) (i : α) (t : Letter) (x : ι) (e : ι×ι) :
    live t (w x i) (w e.1 i) (w e.2 i)=allow (avoid w i t) x e := by
  simp only [live,allow,avoid,decide_eq_true_eq]

theorem active (j : 1≤b) (p : r≤b) {w : Code ι α} {i : α} {t : Letter}
    (h : Cost (L.filter (avoid w i t)) F a) :
    Cost L (block b r t w i F) ((b^2-r)*a) := by
  have s := SorrelTests.window (localCost h j p w i t)
  unfold block
  simpa only [castLive] using s

end Ternary.SorrelCube
