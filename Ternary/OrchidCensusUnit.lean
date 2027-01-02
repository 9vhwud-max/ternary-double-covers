import Ternary.OrchidCensusDiagonal

/-! Read the six ordinary sites as unit sections. -/
namespace Ternary.OrchidCensus
open Cycle Lift
set_option maxHeartbeats 21980000
set_option maxRecDepth 21986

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
theorem one (h : Board C A B X Y W) (t : Pattern A B W) (v : i≠j) :
    Short C (X.filter (siteB A B i j)) (Y.filter (siteB A B i j)) := by
  refine ⟨h.sectionB _ _,?_⟩
  change atB A B Y i j=2^C.length
  rw [at_site h,t,ite_eq_right v,Nat.mul_one]

end Ternary.OrchidCensus
