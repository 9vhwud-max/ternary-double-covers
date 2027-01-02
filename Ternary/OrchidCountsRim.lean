import Ternary.OrchidAlignmentColumn

/-! Count the six off-diagonal demands. -/
namespace Ternary.OrchidCounts
open Cycle Lift
set_option maxHeartbeats 22000000
set_option maxRecDepth 22006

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
open OrchidLight
open OrchidThin
open OrchidSmall
open OrchidUnite
open OrchidCensus
open OrchidAlignment
def rim (A B : Col α) (X : List α) :=
  atB A B X 0 1+atB A B X 0 2+atB A B X 1 0+atB A B X 1 2+atB A B X 2 0+atB A B X 2 1

theorem rim_bound (h : Board C A B X Y W) : rim A B X≤3*X.length :=
  edgeB (left_right h.left).1 (left_right h.right).1

end Ternary.OrchidCounts
