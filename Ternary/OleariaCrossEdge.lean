import Ternary.OleariaInTake

/-! The two endpoint charges on a selected position agree. -/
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
theorem edge (u a : Nat) (X : List α) (p : α → Bool) (S : List (α → Bool)) :
    site (2*u) a X (p::S)*held X S p=site u a X S*held X S p := by
  rcases bit X S p with v | v
  · rw [v,Nat.mul_zero,Nat.mul_zero]
  unfold site
  rw [forced v,←Nat.mul_assoc,Nat.mul_comm a 2,Nat.mul_assoc]
  by_cases t : a*bill X S=u
  · simp [t]
  have e : 2*(a*bill X S)≠2*u := by omega
  simp [e,t]

end Ternary.OleariaCross
