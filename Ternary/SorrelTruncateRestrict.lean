import Ternary.SorrelTravelExpansion

/-! Filtering all three occurrences by a common predicate. -/
namespace Ternary.SorrelTruncate
open Cycle Lift
set_option maxHeartbeats 14160000
set_option maxRecDepth 14166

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
def allow (p : ι → Bool) (x : ι) (e : ι×ι) : Rat :=
  if p x ∧ p e.1 ∧ p e.2 then 1 else 0

theorem restrict (L : List ι) (p : ι → Bool) (F : Pay ι) :
    tri L (fun x e => allow p x e*F x e)=tri (L.filter p) F := by
  rw [SorrelTravel.expand,SorrelTravel.expand]
  simp only [SorrelExchange.takeIf]
  apply SorrelSum.same
  intro y _
  by_cases s : p y
  · rw [ite_eq_left s]
    apply SorrelSum.same
    intro z _
    by_cases t : p z
    · rw [ite_eq_left t]
      apply SorrelSum.same
      intro x _
      simp only [allow,s,t,and_true]
      split <;> split <;> simp [*]
    rw [ite_eq_right t]
    simp [allow,t,Rat.zero_mul,SorrelSum.zero]
  rw [ite_eq_right s]
  simp [allow,s,Rat.zero_mul,SorrelSum.zero]

end Ternary.SorrelTruncate
