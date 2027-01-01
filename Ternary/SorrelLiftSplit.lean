import Ternary.SorrelLiftLocal

/-! Its decomposition into a signed and an exclusion part. -/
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
def unitPrice (b r : Rat) (x y z : Letter) : Rat :=
  if y=z then (if x=y then 1-r else b^2-r) else b-r

def mult (x y z : Letter) : Rat :=
  if x=y ∧ x=z then 2 else if x=y ∨ x=z ∨ y=z then 1 else 0

theorem localSplit (b p : Rat) (x y z : Letter) :
    localQ b (1+2*p) x y z =
      b^2*p*edgeSign x y z+
      half*(mult x y z*unitPrice b (b^2*p) x y z) := by
  have q := halves
  unfold localQ side edgeSign cross mult unitPrice
  rw [table]
  by_cases m : x=y
  · subst y
    by_cases u : x=z
    · subst z; simp only [ite_true]; grind
    grind
  by_cases u : x=z
  · subst z; grind
  by_cases t : y=z <;> grind

end Ternary.SorrelLift
