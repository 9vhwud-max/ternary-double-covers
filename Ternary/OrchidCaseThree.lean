import Ternary.OrchidRatioFull

/-! Finish the case of exactly three sample positions. -/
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
theorem three (h : Board C A B X Y W) (v : W.length=3) :
    13*2^C.length≤3*(X.length+Y.length) := by
  by_cases e : Full A B W
  · match W with
    | [x,y,z] => have a := saturated h e;omega
    | [] | [_] | [_,_] | _::_::_::_::_ => simp [List.length_cons] at v
  have a := hole h (Nat.le_of_eq v.symm) e
  omega

end Ternary.OrchidCase
