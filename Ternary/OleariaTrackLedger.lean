import Ternary.OleariaCrossRoute

/-! Track both kinds of charge at a partial selection. -/
namespace Ternary.OleariaTrack
open Cycle Lift
set_option maxHeartbeats 21440000
set_option maxRecDepth 21446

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
def ledger (u a : Nat) (X : List α) (R S : List (α → Bool)) :=
  receive u a X S + send u a X R S

theorem bottom (u a : Nat) (X : List α) (R : List (α → Bool)) :
    ledger u a X R []=send u a X R [] := by
  simp [ledger,receive,pins]

end Ternary.OleariaTrack
