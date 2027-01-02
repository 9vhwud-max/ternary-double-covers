import Ternary.OleariaIncreaseWitness

/-! Carry exact arithmetic through a further selected test. -/
namespace Ternary.OleariaMinimal
open Cycle Lift
set_option maxHeartbeats 21290000
set_option maxRecDepth 21296

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
open OleariaHold
open OleariaPins
open OleariaRetain
open OleariaIncrease
theorem scale (a : Nat) (X : List α) (p : α → Bool) (P : List (α → Bool)) :
    a*bill X (p::P)=2*a*bill (X.filter p) P := by
  rw [next,←Nat.mul_assoc,Nat.mul_comm a 2]

end Ternary.OleariaMinimal
