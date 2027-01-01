import Ternary.SorrelWitnessGrowth

/-! A three-letter kernel with a square on its diagonal. -/
namespace Ternary.SorrelLift
open Cycle Lift
set_option maxHeartbeats 14190000
set_option maxRecDepth 14196

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable  {w : Code ι α} {x y z : ι} {e q : ι×ι}

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
open SorrelWitness (edgeSign free)
def twist (x y : Letter) : Rat :=
  if x=y then 0 else if y=x+1 then 1 else -1

def side (b : Rat) (x y : Letter) : Rat := if x=y then 1 else b*half

def localQ (b s : Rat) (x y z : Letter) :=
  side b x y * side b x z * (1+s*(twist x y*twist x z))

theorem table : ∀ x y z : Letter,
    twist x y*twist x z = if x=y ∨ x=z then 0 else if y=z then 1 else -1 := by
  decide +kernel

theorem diagonal (b s : Rat) (x y : Letter) :
    localQ b s x y y = if x=y then 1 else (b*half)^2*(1+s) := by
  unfold localQ side
  rw [table]
  split <;> grind

theorem veto (b : Rat) {x y z : Letter} (h : TraceLine.Apart x y z) :
    localQ b 1 x y z=0 := by
  unfold localQ
  rw [table,ite_eq_right (show ¬(x=y ∨ x=z) by exact fun k => k.elim h.1 h.2.1),
    ite_eq_right h.2.2]
  grind

end Ternary.SorrelLift
