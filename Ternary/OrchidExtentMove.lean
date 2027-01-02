import Ternary.OrchidExtentTurn

/-! Reindex the entire board without changing any list. -/
namespace Ternary.OrchidExtent
open Cycle Lift
set_option maxHeartbeats 21810000
set_option maxRecDepth 21816

open Lower Chart
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineRail NerineTwo NerineWide OleariaFace OleariaShare OleariaScope
variable {α : Type} {X Y Z U V W : List α} {x y z : α}
variable {p q s t : α → Bool} {P : List (α → Bool)}
variable {C : List (Col α)} {c A B : Col α} {d k n : Nat}
variable {i j a b e f : Fin 3}
open OrchidSilence
open OrchidUnit
open OrchidWitness
open OrchidTest
open OrchidCost
open OrchidLines
open OrchidMoney
open OrchidMass
open OrchidScreen
open OrchidLift
open OrchidEntry
open OrchidFrame
open OrchidSupport
theorem move (h : Board C A B X Y W) (r : All3 i j a) (l : All3 b e f) :
    Board C (fun u => A (turn i j a u)) (fun u => B (turn b e f u)) X Y W :=
  ⟨turn_cap h.left r,turn_cap h.right l,fun _ _ => h.sectionB _ _,
    h.small.1,h.small.2.1,fun _ _ => h.small.2.2 _ _⟩

end Ternary.OrchidExtent
