import Ternary.OrchidSupportBound

/-! Rotate the three letters independently. -/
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
def turn (i j a u : Fin 3) := if u=0 then i else if u=1 then j else a

def All3 (i j a : Fin 3) := ∀ u : Fin 3, u=i ∨ u=j ∨ u=a

theorem turn_cap (h : Cap A X) (r : All3 i j a) :
    Cap (fun u => A (turn i j a u)) X := by
  intro x v e f
  change A i x=true at e
  change A j x=true at f
  change A a x=false
  obtain ⟨u,b⟩ := omits h v
  rcases r u with rfl | rfl | rfl
  · simp [e] at b
  · simp [f] at b
  exact b

end Ternary.OrchidExtent
