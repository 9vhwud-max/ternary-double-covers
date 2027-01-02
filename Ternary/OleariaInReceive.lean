import Ternary.OleariaOutHold

/-! Record the pins of every doubled intersection. -/
namespace Ternary.OleariaIn
open Cycle Lift
set_option maxHeartbeats 21420000
set_option maxRecDepth 21426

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
def receive (u a : Nat) (X : List α) (S : List (α → Bool)) :=
  site (2*u) a X S * pins X S

theorem at_head (u a : Nat) (X : List α) (p : α → Bool) (S : List (α → Bool)) :
    site u a X (p::S)=site u (2*a) (X.filter p) S := by
  unfold site
  rw [scale]

end Ternary.OleariaIn
