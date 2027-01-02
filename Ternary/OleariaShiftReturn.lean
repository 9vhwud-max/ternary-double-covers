import Ternary.OleariaShiftJoin

/-! Slide a newly selected test past the first group. -/
namespace Ternary.OleariaShift
open Cycle Lift
set_option maxHeartbeats 21330000
set_option maxRecDepth 21336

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
open OleariaFull
open OleariaTrigger
theorem slide (X : List α) (P Q : List (α → Bool)) (p : α → Bool) :
    bill X (P++p::Q)=bill X (p::(P++Q)) := by
  simp only [bill,List.length_append,List.length_cons,Nat.add_succ]
  rw [joined,step,step,joined,NerineRegion.commute X P]

end Ternary.OleariaShift
