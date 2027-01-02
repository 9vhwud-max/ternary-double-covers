import Ternary.OrchidEntryWord

/-! Record only the exterior constraints needed for counting. -/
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
def Cap (A : Col α) (X : List α) := Limited X (A 0) (A 1) (A 2)

structure Board (C : List (Col α)) (A B : Col α) (X Y W : List α) : Prop where
  left : Cap A (X++Y)
  right : Cap B (X++Y)
  sectionB : ∀ i j, Block 2 C (X.filter (siteB A B i j)) (Y.filter (siteB A B i j))
  small : Small C A B Y W

theorem trim (h : Proper C X) (b : A∈C) : Cap A X := by
  intro x a v w
  have u := h x a A b
  unfold arity at u
  cases g : A 2 x <;> simp_all

end Ternary.OrchidFrame
