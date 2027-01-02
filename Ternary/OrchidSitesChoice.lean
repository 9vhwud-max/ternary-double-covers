import Ternary.OrchidSitesHigh

/-! A site with fewer hits or a global volume payment. -/
namespace Ternary.OrchidSites
open Cycle Lift
set_option maxHeartbeats 21920000
set_option maxRecDepth 21926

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
theorem low_or_high (h : Board C A B X Y W) :
    9*2^C.length≤2*Y.length ∨ 2^C.length≤2*X.length := by
  by_cases e : ∀ i j, 2≤atB A B W i j
  · exact Or.inl (high h e)
  right
  apply Classical.byContradiction
  intro l
  apply e
  intro i j
  by_cases a : atB A B W i j≤1
  · have b := low_site h a
    have v : atB A B X i j≤X.length := List.filter_sublist.length_le
    omega
  omega

end Ternary.OrchidSites
