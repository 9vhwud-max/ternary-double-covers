import Ternary.OrchidTopSample

/-! Four sampled occurrences are enough. -/
namespace Ternary.OrchidTop
open Cycle Lift
set_option maxHeartbeats 21930000
set_option maxRecDepth 21936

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
theorem large (h : Board C A B X Y W) (a : 4≤W.length) :
    9*2^C.length≤2*(X.length+Y.length) := by
  have t := sampled h a
  rcases low_or_high h with w | w <;> omega

end Ternary.OrchidTop
