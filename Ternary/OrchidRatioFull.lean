import Ternary.OrchidRatioSurplus

/-! Rotate the estimate back to the original exterior coordinates. -/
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
theorem saturated (h : Board C A B X Y [x,y,z]) (v : Full A B [x,y,z]) :
    39*2^C.length+(Y.length-3*2^C.length)≤9*(X.length+Y.length) := by
  obtain ⟨A',B',p,r⟩ := align h v
  exact numerator p r (Nat.le_refl _)

end Ternary.OrchidRatio
