import Ternary.OrchidCountsLosses

/-! Sum all six line inequalities on the same sample. -/
namespace Ternary.OrchidBill
open Cycle Lift
set_option maxHeartbeats 22010000
set_option maxRecDepth 22016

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
theorem six (h : Board C A B X Y W) (t : Pattern A B W) :
    12*2^C.length≤3*rim A B X+losses A B Y := by
  have l00 := row_price (i:=0) (j:=1) (a:=2) h t (by decide) (by decide) (by decide)
  have l01 := row_price (i:=1) (j:=0) (a:=2) h t (by decide) (by decide) (by decide)
  have l02 := row_price (i:=2) (j:=0) (a:=1) h t (by decide) (by decide) (by decide)
  have l10 := col_price (i:=0) (j:=1) (a:=2) h t (by decide) (by decide) (by decide)
  have l11 := col_price (i:=1) (j:=0) (a:=2) h t (by decide) (by decide) (by decide)
  have l12 := col_price (i:=2) (j:=0) (a:=1) h t (by decide) (by decide) (by decide)
  unfold rim losses
  omega

end Ternary.OrchidBill
