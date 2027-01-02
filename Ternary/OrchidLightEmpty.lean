import Ternary.OrchidTopLarge

/-! A missing site costs two full units. -/
namespace Ternary.OrchidLight
open Cycle Lift
set_option maxHeartbeats 21940000
set_option maxRecDepth 21946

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
open OrchidCentre
open OrchidVolume
open OrchidCount
open OrchidPairs
open OrchidCorners
open OrchidBorder
open OrchidSplit
open OrchidTwo
open OrchidEmpty
open OrchidShape
open OrchidSites
open OrchidTop
def Full (A B : Col α) (W : List α) := ∀ i j, 0<atB A B W i j

theorem empty (h : Board C A B X Y W) (a : ¬Full A B W) :
    2*2^C.length≤X.length := by
  apply Classical.byContradiction
  intro e
  apply a
  intro i j
  by_cases t : atB A B W i j=0
  · have b := zero_site h t
    have v : atB A B X i j≤X.length := List.filter_sublist.length_le
    omega
  omega

end Ternary.OrchidLight
