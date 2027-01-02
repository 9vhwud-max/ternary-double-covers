import Ternary.OrchidMassClean

/-! An ordinary split preserves the count in each tested section. -/
namespace Ternary.OrchidScreen
open Cycle Lift
set_option maxHeartbeats 21760000
set_option maxRecDepth 21766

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
def Thin (C : List (Col α)) (Y : List α) :=
  ∀ c∈C, ∀ y∈Y, c 0 y≠c 1 y

theorem balance (h : Rail k (c::C) X Y) (b : i=0 ∨ i=1) :
    Y.length=2*(Y.filter (c i)).length := by
  have z := NerineWide.sum h.1 []
  rw [zero,zero,zero] at z
  obtain ⟨R,a⟩ := NerinePrice.witness (C:=C) (List.nil_sublist _) k
  have l := a _ _ (step_at h 0)
  have r := a _ _ (step_at h 1)
  rw [zero] at l
  rw [zero,←same_first h.1] at r
  rcases b with rfl | rfl <;> omega

end Ternary.OrchidScreen
