import Ternary.OrchidEntryGrid

/-! Obtain the exact small exterior sample. -/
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
def Small (C : List (Col α)) (A B : Col α) (Y W : List α) :=
  W.Sublist Y ∧ 2^C.length*W.length≤Y.length ∧
    ∀ i j, occ Y (siteB A B i j)=2^C.length*occ W (siteB A B i j)

theorem sample (h : Plane C A B X Y) :
    ∃ W, Small C A B Y W := by
  obtain ⟨W,e,g,v⟩ := common h.1.2
  exact ⟨W,e,g,fun i j => v _ _ (grid h i j).1⟩

end Ternary.OrchidEntry
