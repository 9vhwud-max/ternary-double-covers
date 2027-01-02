import Ternary.OleariaCrossEdge

/-! The unused tests in the selected branch see precisely the filtered rows. -/
namespace Ternary.OleariaCross
open Cycle Lift
set_option maxHeartbeats 21430000
set_option maxRecDepth 21436

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter OleariaHold OleariaPins OleariaMinimal OleariaTrigger
open OleariaLimit OleariaSkip OleariaExtend OleariaRemaining
variable {f g : List (α → Bool) → Nat}
open OleariaFace
open OleariaCube
open OleariaOut
open OleariaIn
theorem route (u a : Nat) (X : List α) (p : α → Bool) (R S : List (α → Bool)) :
    send u a X R (p::S)=send u (2*a) (X.filter p) R S := by
  unfold send
  rw [at_head]
  rfl

end Ternary.OleariaCross
