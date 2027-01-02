import Ternary.OleariaDeleteLower

/-! The first test of a minimal peak is pinned. -/
namespace Ternary.OleariaDelete
open Cycle Lift
set_option maxHeartbeats 21300000
set_option maxRecDepth 21306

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
open OleariaMinimal
theorem first (v : 0<a) (h : Peak u a X (p::P)) : held X P p=1 :=
  holds.mpr (List.filter_eq_self.mp (unchanged v h))

end Ternary.OleariaDelete
