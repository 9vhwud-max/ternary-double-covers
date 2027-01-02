import Ternary.OrchidCensusUnit

/-! Charge the two ordinary sites of an exterior row. -/
namespace Ternary.OrchidAlignment
open Cycle Lift
set_option maxHeartbeats 21990000
set_option maxRecDepth 21996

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
theorem row_price (h : Board C A B X Y W) (t : Pattern A B W)
    (e : j≠i) (v : a≠i) (w : j≠a) :
    4*2^C.length≤3*(atB A B X i j+atB A B X i a)+
      2*debtL Y (siteB A B i j) (siteB A B i a) (siteB A B i i) := by
  apply OrchidMass.line _ (one h t e.symm) (one h t v.symm) (h.sectionB i i)
  intro x r u m
  have g := turn_cap (left_right h.right).2 (order3 j a i w e v)
  simp only [siteB,Bool.and_eq_true] at u m
  have b : B i x=false := g x r u.2 m.2
  simp [siteB,b]

end Ternary.OrchidAlignment
