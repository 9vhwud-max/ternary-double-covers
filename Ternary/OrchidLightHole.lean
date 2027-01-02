import Ternary.OrchidLightEmpty

/-! A sample of three with a hole has still more slack. -/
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
theorem hole (h : Board C A B X Y W) (n : 3≤W.length) (e : ¬Full A B W) :
    5*2^C.length≤X.length+Y.length := by
  have t := sampled h n
  have s := OrchidLight.empty h e
  omega

end Ternary.OrchidLight
