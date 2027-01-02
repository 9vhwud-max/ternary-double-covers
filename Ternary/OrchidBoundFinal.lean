import Ternary.OrchidCaseBoard

/-! The two exterior coordinates need not be synchronized. -/
namespace Ternary.OrchidBound
open Cycle Lift
set_option maxHeartbeats 22040000
set_option maxRecDepth 22046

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
open OrchidCase
theorem plane_bound (h : Plane C A B X Y) :
    13*2^C.length≤3*(X++Y).length := by
  obtain ⟨W,t⟩ := board h
  rw [List.length_append]
  exact board_bound t

end Ternary.OrchidBound
