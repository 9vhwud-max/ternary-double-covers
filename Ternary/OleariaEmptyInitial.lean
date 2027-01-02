import Ternary.OleariaMeasureRight

/-! A delayed first double is automatic with at most one sample unit. -/
namespace Ternary.OleariaEmpty
open Cycle Lift
set_option maxHeartbeats 21550000
set_option maxRecDepth 21556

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
open OleariaTop
open OleariaZero
open OleariaLocal
open OleariaLedger
open OleariaBalance
open OleariaMeasure
theorem first_delay (w : 0<u) (e : X.length≤u) :
    Delayed u 1 1 X P :=
  initial (by simpa only [Nat.one_mul] using e) w

end Ternary.OleariaEmpty
