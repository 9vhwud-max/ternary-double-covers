import Ternary.OleariaFaceCompare

/-! Combine two bills on the same subsets. -/
namespace Ternary.OleariaCube
open Cycle Lift
set_option maxHeartbeats 21400000
set_option maxRecDepth 21406

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter OleariaHold OleariaPins OleariaMinimal OleariaTrigger
open OleariaLimit OleariaSkip OleariaExtend OleariaRemaining
variable {f g : List (α → Bool) → Nat}
open OleariaFace
theorem add (P : List (α → Bool)) (f g : List (α → Bool) → Nat) :
    face P (fun S => f S+g S)=face P f + face P g := by
  induction P generalizing f g with
  | nil => rfl
  | cons p P ih =>
    rw [recurse,recurse,recurse,ih,ih (fun S => f (p::S)) (fun S => g (p::S))]
    omega

end Ternary.OleariaCube
