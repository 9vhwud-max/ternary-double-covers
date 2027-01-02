import Ternary.OrchidActualGeneral

/-! The convenient form with two initial unrestricted coordinates. -/
namespace Ternary.OrchidActual
open Cycle Lift
set_option maxHeartbeats 22050000
set_option maxRecDepth 22056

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
open OrchidBound
def rest (d : Nat) := NerineTransfer.table (fun b : Box (d+2) => b.2.2)

theorem tail {X Y : List (Box (d+2))} (h : Double (X++Y)) (e : Links (rest d) X Y) :
    13*2^d≤3*(X++Y).length := by
  have a := general (X:=X) (Y:=Y) (A:=fun t b => NerineTransfer.accepts b.1 t)
    (B:=fun t b => NerineTransfer.accepts b.2.1 t) h (.refl _) (.refl _) e
  rw [Nat.pow_succ,Nat.pow_succ] at a
  omega

end Ternary.OrchidActual
