import Ternary.OleariaFullPass

/-! Every position of a minimal top intersection is pinned. -/
namespace Ternary.OleariaFull
open Cycle Lift
set_option maxHeartbeats 21310000
set_option maxRecDepth 21316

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
open OleariaDelete
theorem full (v : 0<a) (h : Peak u a X P) : pins X P=P.length := by
  induction P generalizing X a with
  | nil => rfl
  | cons p P ih =>
    rw [pins,first v h,ih (by omega : 0<2*a) (pass h),List.length_cons,Nat.add_comm]

end Ternary.OleariaFull
