import Ternary.OrchidLiftCommon

/-! Extract every rectangle section of a two-coordinate exterior. -/
namespace Ternary.OrchidEntry
open Cycle Lift
set_option maxHeartbeats 21780000
set_option maxRecDepth 21786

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
def siteB (A B : Col α) (i j : Fin 3) := fun x => A i x && B j x

def Plane (C : List (Col α)) (A B : Col α) (X Y : List α) :=
  Links C X Y ∧ Proper (A::B::C) (X++Y) ∧ Grid 2 (A::B::C) (X++Y)

theorem grid (h : Plane C A B X Y) (i j : Fin 3) :
    Block 2 C (X.filter (siteB A B i j)) (Y.filter (siteB A B i j)) := by
  refine ⟨⟨thinner h.1 (fun _ u => u),?_⟩,?_⟩
  · rw [←List.filter_append]
    have g := section_at (section_at h.2.2 i) j
    rw [NemesiaExchange.commute,List.filter_filter] at g
    exact g
  intro x v c e
  exact h.2.1 _ (List.mem_append_left _ (List.mem_filter.mp v).1) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))

end Ternary.OrchidEntry
