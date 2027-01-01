import Ternary.SorrelDenominatorInclusive

/-! Excluding two prescribed distinct occurrences. -/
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
def fresh (x : ι) (e : ι×ι) := x≠e.1 ∧ x≠e.2

instance (x : ι) (e : ι×ι) : Decidable (fresh x e) := by
  unfold fresh
  infer_instance

theorem remove (d : L.Nodup) (h : e∈pairs L) (F : ι → Rat) :
    tot L (fun x => if fresh x e then F x else 0)=tot L F-(F e.1+F e.2) := by
  obtain ⟨a,b,k⟩ := good h
  rw [←SorrelSum.single d a F,←SorrelSum.single d b F,←SorrelSum.plus,←SorrelSum.minus]
  apply SorrelSum.same
  intro x _
  unfold fresh
  split <;> split <;> split <;> grind

end Ternary.SorrelHolder
