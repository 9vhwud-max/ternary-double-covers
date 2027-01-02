import Ternary.OrchidSupportOmit

/-! Every coordinate predicate restricts to sublists. -/
namespace Ternary.OrchidSupport
open Cycle Lift
set_option maxHeartbeats 21800000
set_option maxRecDepth 21806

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
theorem mono (h : Cap A X) (a : Y⊆X) : Cap A Y :=
  fun x e => h x (a e)

theorem left_right (h : Cap A (X++Y)) : Cap A X ∧ Cap A Y :=
  ⟨mono h (fun _ a => List.mem_append_left _ a),mono h (fun _ a => List.mem_append_right _ a)⟩

end Ternary.OrchidSupport
