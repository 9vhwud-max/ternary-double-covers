import Ternary.OrchidCountsRim

/-! The charge is paid from a single diagonal surplus. -/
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
def losses (A B : Col α) (Y : List α) :=
  debtL Y (siteB A B 0 1) (siteB A B 0 2) (siteB A B 0 0) +
  debtL Y (siteB A B 1 0) (siteB A B 1 2) (siteB A B 1 1) +
  debtL Y (siteB A B 2 0) (siteB A B 2 1) (siteB A B 2 2) +
  debtL Y (siteB A B 1 0) (siteB A B 2 0) (siteB A B 0 0) +
  debtL Y (siteB A B 0 1) (siteB A B 2 1) (siteB A B 1 1) +
  debtL Y (siteB A B 0 2) (siteB A B 1 2) (siteB A B 2 2)

theorem loss_bound (h : Board C A B X Y W) (t : Pattern A B W) :
    losses A B Y+24*2^C.length≤8*Y.length := by
  have v := damageB (left_right h.left).2 (left_right h.right).2
  rw [zeros h t,zeros h t,zeros h t] at v
  unfold losses debtL
  omega

end Ternary.OrchidCounts
