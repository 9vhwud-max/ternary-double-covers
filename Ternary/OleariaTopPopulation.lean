import Ternary.OleariaTopDisjoint

/-! Count all three levels inside the cube. -/
namespace Ternary.OleariaTop
open Cycle Lift
set_option maxHeartbeats 21490000
set_option maxRecDepth 21496

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter OleariaHold OleariaPins OleariaMinimal OleariaTrigger
open OleariaLimit OleariaSkip OleariaExtend OleariaRemaining
variable {f g : List (α → Bool) → Nat}
open OleariaFace OleariaCube OleariaOut OleariaIn
open OleariaShare
open OleariaLayer
theorem population (w : 0<u) (a : Nat) (X : List α) (P : List (α → Bool)) :
    layer 0 a X P + layer u a X P + layer (2*u) a X P≤2^P.length := by
  have e := OleariaFace.compare (P:=P) (f:=fun S =>
    site 0 a X S+site u a X S+site (2*u) a X S) (g:=fun _ => 1)
    (fun S _ => disjoint w a X S)
  rw [constant,Nat.mul_one,OleariaCube.add,OleariaCube.add] at e
  exact e

end Ternary.OleariaTop
