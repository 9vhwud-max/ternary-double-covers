import Ternary.OrchidFrameTrim

/-! Pass from columns to the counting form. -/
namespace Ternary.OrchidFrame
open Cycle Lift
set_option maxHeartbeats 21790000
set_option maxRecDepth 21796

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
theorem board (h : Plane C A B X Y) : ∃ W, Board C A B X Y W := by
  obtain ⟨W,v⟩ := sample h
  exact ⟨W,trim h.2.1 List.mem_cons_self,
    trim h.2.1 (List.mem_cons_of_mem _ List.mem_cons_self),grid h,v⟩

end Ternary.OrchidFrame
