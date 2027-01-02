import Ternary.OrchidExtentMove

/-! Fill a triple beginning with given letters. -/
namespace Ternary.OrchidCentre
open Cycle Lift
set_option maxHeartbeats 21820000
set_option maxRecDepth 21826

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
open OrchidExtent
theorem order3 (a b e : Fin 3) (v : a≠b) (w : a≠e) (z : b≠e) :
    All3 a b e := by
  intro u
  omega

theorem order2 (a b : Fin 3) (v : a≠b) : ∃ e, All3 a b e := by
  have s : ∀ a b : Fin 3, a≠b → ∃ e : Fin 3, a≠e ∧ b≠e := by decide
  obtain ⟨e,l,r⟩ := s a b v
  exact ⟨e,order3 _ _ _ v l r⟩

theorem order1 (a : Fin 3) : ∃ b e, All3 a b e := by
  obtain ⟨b,h⟩ := (show ∀ a : Fin 3, ∃ b, a≠b from by decide) a
  exact ⟨b,order2 a b h⟩

end Ternary.OrchidCentre
