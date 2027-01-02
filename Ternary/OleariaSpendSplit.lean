import Ternary.OleariaSpendBase

/-! Decompose a whole cube before taking the two induction bounds. -/
namespace Ternary.OleariaSpend
open Cycle Lift
set_option maxHeartbeats 21450000
set_option maxRecDepth 21456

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
open OleariaCross
open OleariaTrack
theorem branches (u a : Nat) (X : List α) (p : α → Bool) (P R : List (α → Bool)) :
    face (p::P) (ledger u a X R) =
    face P (ledger u a X (p::R))+face P (ledger u (2*a) (X.filter p) R) := by
  rw [recurse,←OleariaCube.add,←OleariaCube.add]
  exact agree (fun S _ => OleariaTrack.split u a X p R S)

end Ternary.OleariaSpend
