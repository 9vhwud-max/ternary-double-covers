import Ternary.OleariaEmptyInitial

/-! Bound the excess positive mass and charge missing intersections. -/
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
theorem average (w : 0<u) (e : X.length≤u)
    (h : Jump u 1 X P) :
    2*total X P+3*(u*layer 0 1 X P)≤3*(2^P.length*u) :=
  simple w h (first_delay w e)

end Ternary.OleariaEmpty
