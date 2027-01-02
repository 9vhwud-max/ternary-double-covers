import Ternary.OleariaCubeAdd

/-! Extract a common price and total a constant over a cube. -/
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
theorem pay (P : List (α → Bool)) (a : Nat) (f : List (α → Bool) → Nat) :
    face P (fun S => a*f S)=a*face P f := by
  induction P generalizing f with
  | nil => rfl
  | cons p P ih =>
    rw [recurse,recurse,ih,ih (fun S => f (p::S)),Nat.mul_add]

theorem constant (P : List (α → Bool)) (u : Nat) :
    face P (fun _ => u)=2^P.length*u := by
  induction P with
  | nil => simp [face]
  | cons p P ih =>
    rw [recurse,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    omega

end Ternary.OleariaCube
