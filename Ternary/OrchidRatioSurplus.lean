import Ternary.OrchidBillSheet

/-! Keep the amount above the sample size. -/
namespace Ternary.OrchidRatio
open Cycle Lift
set_option maxHeartbeats 22020000
set_option maxRecDepth 22026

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
theorem numerator (h : Board C A B X Y W) (t : Pattern A B W) (v : 3≤W.length) :
    39*2^C.length+(Y.length-3*2^C.length)≤9*(X.length+Y.length) := by
  have e := sampled h v
  have g := bill_sheet h t
  omega

end Ternary.OrchidRatio
