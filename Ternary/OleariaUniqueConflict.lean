import Ternary.OleariaSkipUnused

/-! Two held tests quadruple the original bill. -/
namespace Ternary.OleariaUnique
open Cycle Lift
set_option maxHeartbeats 21370000
set_option maxRecDepth 21376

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
open OleariaShift
open OleariaLimit
open OleariaExtend
open OleariaSkip
theorem four (v : held X S p=1) (w : held X S q=1) :
    bill X (S++[p,q])=4*bill X S := by
  have e : held X (q::S) p=1 := by
    have f := stronger (X:=X) (Y:=X) (fun _ u => u)
      (P:=S) (Q:=q::S) (fun _ u => List.mem_cons_of_mem _ u) p
    have g := bit X (q::S) p
    omega
  rw [slide,next,slide (X.filter p) S [] q,List.append_nil,←next,forced e,forced w]
  omega

end Ternary.OleariaUnique
