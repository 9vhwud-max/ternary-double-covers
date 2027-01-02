import Ternary.OrchidCaseThree

/-! The complete bound from all sample sizes. -/
namespace Ternary.OrchidCase
open Cycle Lift
set_option maxHeartbeats 22030000
set_option maxRecDepth 22036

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
open OrchidCounts
open OrchidBill
open OrchidRatio
theorem board_bound (h : Board C A B X Y W) :
    13*2^C.length≤3*(X.length+Y.length) := by
  have p : 0<2^C.length := Nat.pow_pos (by decide)
  by_cases e : W.length≤2
  · have t := OrchidShape.small h e
    omega
  by_cases v : W.length=3
  · exact three h v
  have t := large h (by omega)
  omega

end Ternary.OrchidCase
