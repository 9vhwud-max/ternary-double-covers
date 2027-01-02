import Ternary.NerineRegionDivide

/-! Clear the denominator of an all-positive joint event. -/
namespace Ternary.NerineBudget
open Cycle Lift
set_option maxHeartbeats 20870000
set_option maxRecDepth 20876

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
def bill (X : List α) (P : List (α → Bool)) :=
  2^P.length * (keep X P).length

theorem zero (X : List α) : bill X []=X.length := by
  simp [bill,keep]

theorem next (X : List α) (p : α → Bool) (P : List (α → Bool)) :
    bill X (p::P)=2*bill (X.filter p) P := by
  simp only [bill,List.length_cons,Nat.pow_succ,step]
  rw [Nat.mul_comm _ 2,Nat.mul_assoc]

end Ternary.NerineBudget
