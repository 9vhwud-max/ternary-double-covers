import Ternary.OleariaLayerRule

/-! The three sampled levels cannot overlap. -/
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
theorem disjoint (w : 0<u) (a : Nat) (X : List α) (S : List (α → Bool)) :
    site 0 a X S+site u a X S+site (2*u) a X S≤1 := by
  unfold site
  split <;> split <;> split <;> omega

end Ternary.OleariaTop
